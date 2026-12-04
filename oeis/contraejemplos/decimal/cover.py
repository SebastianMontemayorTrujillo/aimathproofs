from itertools import permutations
from math import prod
from sys import argv

def crt(pairs):
    n,m=0,1
    for p,r in pairs:
        n+=m*((r-n)*pow(m,-1,p)%p)
        m*=p
    return n,m

def initial():
    found=[]
    for L in range(5,32,2):
        for ps in permutations([137,353,449,641,1409,5882353],3):
            pairs=[(p,0) for p in [7,11,101,73,17,353]]
            if any(p in (q for q,_ in pairs) for p in ps):continue
            for d,p in zip([1,3,9],ps):
                pairs.append((p,2*d*(pow(10,L,p)-1)*pow(9,-1,p)%p))
            n,m=crt(pairs)
            n+=max(0,(10**(L-1)-n+m-1)//m)*m
            if n%3==0:n+=m
            if n>=10**L:continue
            if all(any(int(str(d)*i+str(n)+str(d)*i)%p==0 for p,_ in pairs) for i in range(1,33) for d in (1,3,7,9)):found.append((n,L,pairs))
    print(min(found),flush=True)

periods=[(6,[7,11,13,37]),(8,[11,73,101,137]),(12,[7,11,13,37,101,9901]),(16,[11,17,73,101,137,5882353]),(18,[7,11,13,19,37,52579,333667]),(24,[7,11,13,37,73,101,137,9901,99990001]),(30,[7,11,13,31,37,41,211,241,271,2161,9091,2906161]),(32,[11,17,73,101,137,353,449,641,1409,5882353,69857]),(36,[7,11,13,19,37,101,9901,52579,333667]),(48,[7,11,13,17,37,73,101,137,9901,5882353,99990001])]
def solve(T,ps,L,current):
    Ds=[1,3,7,9]
    if T%3==0:ps=[3]+ps
    options=[]
    # Cell index T*j+m.
    for p in ps:
        if (10**T-1)//9%p:continue
        cs={}
        for j,d in enumerate(Ds):
            for m in range(T):
                x=10**m
                r=(-(x-1)//9*d*(10**L*x+1)*pow(x,-1,p))%p
                if p==3 and r==0 or p==11 and L%2==0 and r==0:continue
                cs[r]=cs.get(r,0)|(1<<(j*T+m))
        options.append((p,cs))
    cells=T*4
    allmask=(1<<cells)-1
    upper=min(current,10**L)
    lower=10**(L-1)
    if lower>=upper:return
    def rec(full,opts,chosen,n,M):
        nonlocal upper
        if full==allmask:
            n+=max(0,(lower-n+M-1)//M)*M
            while n<upper and (n%3==0 or (L%2==0 and n%11==0)):n+=M
            if n<upper:
                upper=n
                print('HIT',n,L,T,chosen,flush=True)
            return
        if n>=upper:return
        count=full.bit_count()
        if count+sum(max((mask&~full).bit_count() for mask in cs.values()) for p,cs in opts)<cells:return
        i=(allmask^full)&(~(allmask^full)+1)
        entries=[]
        for p,cs in opts:
            for r,mask in cs.items():
                if mask&i:entries.append((-(mask&~full).bit_count(),p,r,mask))
        for _,p,r,mask in sorted(entries):
            nn=n+M*((r-n)*pow(M,-1,p)%p)
            if nn>=upper:continue
            rec(full|mask,[(q,cs) for q,cs in opts if q!=p],chosen+[(p,r)],nn,M*p)
    rec(0,options,[],0,1)
    return upper if upper<min(current,10**L) else None

if __name__=='__main__':
    initial()
    best=10**28
    for L in range(8,22):
        if 10**(L-1)>=best:break
        for T,ps in periods:
            h=solve(T,ps,L,best)
            if h:best=h
