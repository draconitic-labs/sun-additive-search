"""Independently reconstruct the record witnesses from the original forms."""
import sys
from math import isqrt
from pathlib import Path

def powers(p,n):
    x,e=1,0
    while x<=n:
        yield x,e
        x*=p
        e+=1

def smooth(p,n):
    for x,i in powers(p,n):
        for y,j in powers(2,n//x):
            yield x*y,(j,i)

def forms(seq,n):
    if seq=='A303656':
        for x,a in powers(3,n):
            for y,b in powers(5,n-x):
                yield x+y,(a,b)
    elif seq=='A308734':
        for x,a in smooth(3,isqrt(n)):
            for y,b in smooth(5,isqrt(n-x*x)):
                yield x*x+y*y,a+b
    elif seq=='A281976':
        for a in range(isqrt(isqrt(n))+1):
            x=a*a
            for y in range(isqrt(n-x*x)+1):
                v=x+24*y
                if isqrt(v)**2==v:yield x*x+y*y,(x,y)
    else:raise ValueError(seq)

def represent(n):
    for x in range(isqrt(n//2)+1):
        t=n-x*x
        y=isqrt(t)
        if y*y==t:return x,y
    raise ValueError(n)

def inspect(seq,n,d,h):
    choices=dict(forms(seq,d))
    assert d in choices and len(choices)==h,(seq,n,d,len(choices),h)
    x,y=represent(n-d)
    p=choices[d]
    if seq=='A303656':
        a,b=p
        assert n==x*x+y*y+3**a+5**b
    elif seq=='A308734':
        a,b,c,e=p
        assert n==x*x+y*y+(2**a*3**b)**2+(2**c*5**e)**2
    else:
        a,b=p
        assert n==x*x+y*y+a*a+b*b and x<=y
        assert isqrt(a)**2==a and isqrt(a+24*b)**2==a+24*b
    print(seq,n,d,h,p,x,y,flush=True)
    if len(sys.argv)==3:
        for t in sorted(choices):
            if t<d:print(n-t,file=earlier)

if __name__=='__main__':
    if len(sys.argv)==3:
        earlier=Path(sys.argv[2]).open('w')
    for l in Path(sys.argv[1]).read_text().splitlines():
        if not l.startswith('record '):continue
        _,seq,n,_,d,_,h=l.split()
        inspect(seq,int(n),int(d),int(h))
    if len(sys.argv)==3:
        earlier.close()
