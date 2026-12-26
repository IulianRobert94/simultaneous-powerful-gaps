#!/usr/bin/env python3
"""Rational check of the conditional two-profile estimate.
Iulian Robert Andrei, Independent researcher, Bucharest, Romania.
OpenAI Codex assisted as a research, proof and implementation tool.

Only Python's standard library is needed. No candidate enumeration is used.
The spectral comparison and local arithmetic lemmas remain external premises.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O so every assertion is checked")

GRID = 10**17


def cap(x):
    return Q(-((-x * GRID) // 1), GRID)


def floor(x):
    return Q((x * GRID) // 1, GRID)


class I:
    """Closed rational intervals with outward rounding."""

    def __init__(self, lo, hi=None):
        self.lo = floor(Q(lo))
        self.hi = cap(Q(lo if hi is None else hi))
        assert self.lo <= self.hi

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __add__(self, y):
        y = box(y)
        return I(self.lo + y.lo, self.hi + y.hi)

    __radd__ = __add__

    def __sub__(self, y):
        return self + (-box(y))

    def __rsub__(self, y):
        return box(y) - self

    def __mul__(self, y):
        y = box(y)
        z = [a*b for a,b in product([self.lo,self.hi],[y.lo,y.hi])]
        return I(min(z), max(z))

    __rmul__ = __mul__

    def __truediv__(self, y):
        y = box(y)
        assert y.lo > 0
        return self * I(1/y.hi, 1/y.lo)

    def __rtruediv__(self, y):
        return box(y) / self

    def __str__(self):
        return f"[{int(self.lo*GRID)}, {int(self.hi*GRID)}]/10^17"


def box(x):
    return x if isinstance(x, I) else I(x)


def lower(x,y):
    x,y = box(x),box(y)
    return I(min(x.lo,y.lo), min(x.hi,y.hi))


def upper(x,y):
    return -lower(-box(x),-box(y))


def clip(x,a,b):
    return upper(a,lower(x,b))


def series(x):
    """Bounds for log(x) on [1,2], using 24 odd powers and a geometric tail."""
    assert Q(1) <= x <= 2
    t = (x-1)/(x+1)
    assert isinstance(t,Q)
    v = 2*sum(t**j/j for j in range(1,48,2))
    return I(v, v+2*t**49/(49*(1-t*t)))


LOG2 = series(Q(2))


@lru_cache(None)
def logq(x):
    assert isinstance(x,Q) and x>0
    b = 0
    while x > 2:
        x /= 2
        b += 1
    while x < 1:
        x *= 2
        b -= 1
    return b * LOG2 + series(x)


def ln(x):
    z=box(x)
    return I(logq(z.lo).lo,logq(z.hi).hi)


def root_upper(x,d):
    assert Q(0) <= x <= 1
    lo,hi = 0,GRID
    while hi-lo>1:
        m=(lo+hi)//2
        if Q(m,GRID)**d >= x:
            hi=m
        else:
            lo=m
    assert Q(hi,GRID)**d >= x
    return Q(hi,GRID)


def coeff(x):
    """The entropy coefficient x log x, with zero used at shared endpoints."""
    if x.lo <= 0:
        assert x.hi >= 0
        # The input is nonnegative by the interval layout. At zero its value
        # is zero, and this function decreases on [0,1/4].
        assert x.hi <= Q(1,4)
        return I(0) if x.hi == 0 else I((x.hi*ln(x.hi)).lo,0)
    return x*ln(x)


# Gamma_0 > 2.415 from gamma > H_10000-log(10001) and pi > 3.14159.
H = Q(sum(GRID//k for k in range(1,10001)),GRID)
assert (H-ln(10001)+ln(Q(628318,100000))).lo > Q("2.415")
GAMMA = Q("2.415")


def correction(zones,R,lam):
    """Justin, Appendix A, including both factors 1/2 on the scalar interaction."""
    data=[(1/b,1/a,j) for a,b,j in zones][::-1]
    F=coeff
    C=sum(j*j*(F(h)-F(l)-F(h-l)-(h-l)*GAMMA)
          for l,h,j in data)/2
    D,S=I(0),I(0)
    for i,(l,h,j) in enumerate(data):
        for k,(u,v,o) in enumerate(data):
            if i<k:
                assert h.lo <= u.hi
                C-=j*o*(F(v-l)-F(u-l)-F(v-h)+F(u-h))/2
            D+=j*o*(F(h+v)-F(h+u)-F(l+v)+F(l+u))/4
            for p,q in ((2,2),(2,4),(2,8),(3,3),(3,9)):
                S+=j*o*ln(p)*upper(0,lower(h,v/q)-upper(l,u/q))/2
    # This is an upper bound because GAMMA is replaced by a lower bound.
    return (C+D+S)/(2*R)+ln(12)*(1+2*lam)/8


def score(zones,R,d):
    """Twelve simple branches at weight c/6, after the target charge."""
    V=I(0)
    for u,v,j in zones:
        a=1 if j==1 else d
        x,y=clip(6*a,u,v),clip(6*(2-a),u,v)
        V+=j*(ln(x*y/(u*v))/6+a*(1/x-1/y)+2*(1/y-1/v))/2
    return 12*(V-LOG2/6)/R


# Pineda Montoya, Lemmas 5.6--5.7, exactly three rounds for each request.
HALF=Q(1,2)


@lru_cache(None)
def propagate(x,j):
    result=x[j]
    for h,t in enumerate(x):
        if h==j or t==0:
            continue
        def a(i):
            return Q(2)**(i-h)
        def b(i):
            return HALF*min(1,a(i))
        z=tuple(Q(0) if i in (j,h) else max(Q(0),min(u,a(i)*t)-b(i))
                for i,u in enumerate(x))
        result=max(result,min(a(j)*t,b(j)+propagate(z,j)))
    return result


def saving(word,sequence,c,D,bin_number):
    a=bin_number*D/8
    b=(bin_number+1)*D/8
    n=len(word)
    s=[0]*n
    value=Q(0)
    for i in map(int,sequence):
        assert s[i]<int(word[i])
        x=tuple(Q(0) if j==0 else c+(a if j==2 else 0) for j in s)
        y=tuple(a if j==2 else Q(0) for j in s)
        for _ in range(3):
            X=tuple(propagate(x,j) for j in range(n))
            Y=tuple(propagate(y,j) for j in range(n))
            x=tuple(max(X[j],c+Y[j]) if s[j] else X[j] for j in range(n))
            y=tuple(max(Y[j],X[j]-c) if s[j] else Y[j] for j in range(n))
        if s[i]==0:
            add=min(x[i],c+y[i])
        else:
            z=tuple(max(Q(0),y[h]+min(1,Q(2)**(h-i))*(c-HALF))
                    if h!=i and s[h]>0 else Q(0) for h in range(n))
            add=D-b+min(propagate(z,i)+a,y[i])
        value+=add*Q(2)**(-i)
        s[i]+=1
    assert s==list(map(int,word))
    return value


WORDS=["1122","1121","1221","122","121"]
SEQ1=["322103","32210","322110","22110","2110"]
SEQ2=["332210","30221","221130","22110","1120"]
TABLE=[
    (Q(3,8),Q(1),[88,72,102,80,60]),
    (Q(3,8),Q(3,2),[88,72,102,80,60]),
    (Q(7,16),Q(3,2),[88,76,103,80,62]),
    (Q(1,2),Q(1),[88,80,104,80,64]),
    (Q(5,8),Q(1,2),[90,78,96,78,64]),
    (Q(3,4),Q(0),[80,72,76,56,56]),
    (Q(7,8),Q(0),[80,76,78,60,60]),
    (Q(1),Q(0),[80,80,80,64,64]),
    (Q(5,16),Q(2),[84,66,101,80,58]),
    (Q(4,16),Q(2),[80,64,100,80,56]),
    (Q(3,16),Q(2),[76,60,99,80,54]),
    (Q(2,16),Q(2),[72,56,98,80,52]),
    (Q(1,16),Q(2),[68,47,97,80,50]),
    (Q(0),Q(3,2),[63,16,96,80,48]),
    (Q(0),Q(7,6),[49,16,96,80,48]),
]


def check_dyadic_table():
    for c,D,row in TABLE:
        seq=SEQ1 if c>=Q(3,8) else SEQ2
        for word,key,v in zip(WORDS,seq,row):
            check=min(saving(word,key,c,D,k) for k in range(8))
            assert 128*check==v,(c,D,word,128*check,v)
    print("Verified 600 dyadic bins, all exact.")


def zone_masses(z,p,R):
    """Integrate each word over 1 <= u < p, splitting at every shifted endpoint."""
    cuts=[I(1),I(p)]
    for x in z[1:]:
        while x.lo>=p:
            x=x/p
        assert x.lo>=1 and x.hi<p
        if not any((y.lo,y.hi)==(x.lo,x.hi) for y in cuts):
            cuts.append(x)
    cuts.sort(key=lambda t:t.lo)
    mass={}
    for l,h in zip(cuts,cuts[1:]):
        assert l.hi < h.lo
        t=(l.hi+h.lo)/2
        w=""
        while t<11:
            assert all(t<x.lo or x.hi<t for x in z)
            w+=str(1+sum(x.hi<t for x in z[1:])%2)
            t*=p
        mass[w]=mass.get(w,I(0))+(1/l-1/h)/R
    return mass


def two_loss(mass,s,s3,J,lam):
    assert set(mass)<=set(WORDS)
    L=[D*lam-sum(Q(v,128)*mass.get(w,I(0)) for w,v in zip(WORDS,row))
       for _,D,row in TABLE]
    cases=[48*L[0],48*L[1]-24*lam]
    cases += [m*s+48*L[m+1]-16*max(3-m,0)*lam for m in range(1,7)]
    cases += [7*s-2*s3+36*L[7]-J]
    cases += [48*L[7+k]-k-(48-2*k)*lam for k in range(1,6)]
    cases += [12*L[13]+36*L[14]-6]
    return max(r.hi for r in cases)


def three_loss(mass,s,s1,s3,J,lam):
    def L(d):
        f=min(d,HALF+(d-HALF)/3,Q(2,3))
        savings={"122":min(4*d/9,Q(1,9)+f/3),"121":min(d/3,Q(2,9)),
                 "12":Q(1,6),"22":Q(1,3),"11":Q(0)}
        return lam*d-sum(m*savings[w] for w,m in mass.items())
    cases=[12*L(HALF)+36*L(Q(4,3)),48*L(Q(9,8)),
           3*s-2*s3+36*L(Q(4,3))-J,
           s+12*L(HALF)+36*L(Q(2))-32*lam,
           2*s-s1+36*L(Q(5,3))-J-16*lam,
           12*L(Q(17,12))+36*L(Q(61,36))-24*lam]
    return max(r.hi for r in cases)


def constants(label,z):
    zones=[(a,b,1+i%2) for i,(a,b) in enumerate(zip(z,z[1:]))]
    assert all(a.hi<b.lo for a,b,j in zones)
    R=sum(j*(1/a-1/b) for a,b,j in zones)
    lam=sum(1/a-1/b for a,b,j in zones if j==2)/R
    phi=correction(zones,R,lam)
    s,s1,s3=[score(zones,R,d) for d in (Q(2,3),Q(1,2),Q(3,4))]
    assert s3.lo>s.hi and s.lo>1 and s.hi<2
    J2=Q(3,2)/R
    J3=6*(Q(1,3)-1/lower(6,z[2]))/R
    b2=two_loss(zone_masses(z,2,R),s,s3,J2,lam)
    b3=three_loss(zone_masses(z,3,R),s,s1,s3,J3,lam)
    beta=46*lam/(s-1)
    print(label,"s =",s,"   beta =",beta)
    print(label,"Phi <=",phi.hi,"  b2 <=",b2,"   b3 <=",b3)
    print(label,"R =",R," lambda =",lam)
    base=(6+b2)*LOG2+b3*ln(3)+48*phi
    def bits(N):
        assert N>=80
        Y=2**N-1
        assert Q(2000,64*Y)<Q(1,10**18)
        t=Q(1,10**6)
        assert (1+t)*(9+t)**3 < 64*Q("11.4")
        a=root_upper(Q("11.4")/Y,18)
        b=root_upper(Q(32,Y),6)
        E=18*ln(1+a)+6*b+Q(32,2**N)+2*s/(Y*2)
        return ((base+E)/((s-1)*LOG2)).hi
    return beta,bits


def verify_constants():
    # The polynomial is increasing on (1,3) as each positive factor increases.
    def g(r):
        return 11*(16-(3-r)**2)*(64-(3-r)**2)-9216
    rho=I("1.4510563878664701","1.4510563878664702")
    assert g(rho.lo)<0<g(rho.hi)
    A=[I(1),1+rho,7-rho,5+rho,11-rho,I(11)]
    B=list(map(I,[1,Q(12,5),Q(48,5),11]))
    ba,fa=constants("A",A)
    bb,fb=constants("B",B)
    # Exact equality beta_A=46/rho uses Justin, Proposition 9.
    assert ba.lo>Q("31.70") and ba.hi<Q("31.702")
    assert bb.hi<Q("32.12")
    for N,bound in [(80,"84.65"),(141,"81"),(252,"80.6")]:
        result=fa(N)
        print("A at",N,"bits <",bound,"certified by",result)
        assert result<Q(bound)
    for N,bound in [(81,"81"),(84,"80.70"),(87,"80.35"),(94,"79.85"),
                    (102,"79.20"),(109,"78.75"),(115,"78.46"),
                    (133,"77.98"),(137,"77.95")]:
        result=fb(N)
        print("B at",N,"bits <",bound,"certified by",result)
        assert result<Q(bound)


if __name__=="__main__":
    check_dyadic_table()
    verify_constants()
    print("All rational checks passed. The spectral and local premises are external.")
