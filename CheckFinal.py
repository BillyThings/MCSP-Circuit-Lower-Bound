"""Exact arithmetic and countermodels for Step 5.26. Python 3.10+."""
from fractions import Fraction as Q
from itertools import product
from math import ceil

if not __debug__:
    raise SystemExit("Run without -O so that assertions are checked.")

def op(f,x,y,mask):
    # bit 2*a+b is the result on (a,b). Evaluate all rows at once.
    bits = (mask ^ (x|y), (mask ^ x)&y, x&(mask ^ y), x&y)
    return sum(z for j,z in enumerate(bits) if f >> j & 1)

def cols(n):
    return tuple(sum(((a>>j)&1)<<a for a in range(1<<n)) for j in range(n))

def generate(n,steps,model):
    mask=(1<<(1<<n))-1
    def closure(w):
        if model=='plain': return w
        return w | {v ^ mask for v in w}
    def extend(w):
        for x,y in product(w,repeat=2):
            for f in (range(16) if model!='dm' else (8,14)):
                yield closure(w | {op(f,x,y,mask)})
    inputs = frozenset(cols(n))
    cases = {closure(inputs if model=='plain' else inputs | {0})}
    levels = [set.union(*(set(w) for w in cases))]
    for _ in range(steps):
        cases={v for w in cases for v in extend(w)}
        levels.append(set().union(*cases))
    return levels

def compare():
    for n in (1,2,3):
        a=generate(n,n,'signed')
        b=generate(n,n,'plain')
        assert len(a[0])==2*n+2 and len(b[0])==n and a[0]!=b[0]
        assert a[1:]==b[1:]
        assert all(x<=y for x,y in zip(a,a[1:]))
        print('n',n,'signed sizes',list(map(len,a)),'plain sizes',list(map(len,b)))
    x,y=cols(2)
    p=generate(2,1,'signed')
    dm=generate(2,3,'dm')
    assert x^y in p[1] and x^y not in dm[2] and x^y in dm[3]
    print('Two-input XOR needs one full-basis gate or three AND/OR gates with free complements.')
    assert len(generate(3,1,'signed')[1])<256
    print('Choosing a constant separately for each address would accept all 256 three-variable tables.')

def hardwire():
    # Two variable inputs and a threshold bit. Both gates have arbitrary
    # operands, truth tables, and order. Represent a hardwired 1 as a
    # negated zero and move that sign into each consuming operation.
    total=0
    for b in (0,1):
        mask=15
        fixed=(*cols(2),0,0)
        pol=(0,0,0,b,0,0)
        raw=(*cols(2),0,mask*b)
        def tr(i,j,f):
            return sum(((f>>(((a^pol[i])<<1)|(v^pol[j])))&1)<<(2*a+v)
                       for a,v in product((0,1),repeat=2))
        for i,j,f in product(range(4),range(4),range(16)):
            r=raw+(op(f,raw[i],raw[j],mask),)
            u=fixed+(op(tr(i,j,f),fixed[i],fixed[j],mask),)
            for k,l,h in product(range(5),range(5),range(16)):
                rr=r+(op(h,r[k],r[l],mask),)
                uu=u+(op(tr(k,l,h),u[k],u[l],mask),)
                for p in range(6):
                    assert rr[p] == uu[p] ^ (mask*pol[p])
                    assert rr[p]^mask == uu[p] ^ (mask*(1-pol[p]))
                total+=12
    print('Signed output and threshold restrictions for two-gate circuits:',total)

def coeff():
    c=Q(633,316)
    assert c==2+Q(1,316)
    for n in list(range(112,1025))+[1791,1792,1793,4096,7167,7168,7169,65536,1835007,1835008,1835009]:
        N=1<<n
        D=1+(n+1)*(4+2*(2*n+1).bit_length())
        B=1<<(((n//7).bit_length()-1)//2)
        assert 7*B*B<=n<28*B*B
        t=Q((B-1)**2,B*B)
        price=64+252/t
        low=2*N-4+max(0,(N-50*D+64)/price)
        toy=ceil(c*N)-1
        assert low<=toy<c*N
        assert 513*low>=1027*N
        if n>=1792: assert 351*low>=703*N
        if n>=1835008: assert 317*low>=635*N
        if n in (112,1792,1835007,1835008):
            print('n',n,'blocks',B,'denominator',price,'floor clears 2+1/317:',317*low>=635*N)
    for n in range(13):
        codes={tuple((s>>j)&1 for j in range(n+1)) for s in range((1<<n)+1)}
        assert len(codes)==(1<<n)+1
    assert 64+252/Q(511**2,512**2)<Q(31699,100)
    print('Exact finite estimates, integer endpoint countermodel, binary codes: PASS')

if __name__=='__main__':
    compare()
    hardwire()
    coeff()
    print('PASS')
