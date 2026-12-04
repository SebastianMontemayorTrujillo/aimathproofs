from wide import ds

def correction(a, c, r, q, m):
    n = (a*100**m+11-a)//11
    k = 11*c*100**q+r
    return ds(n*k)-9*m-r

def search(a, clim, rlim):
    q, m = 4, 10
    for c in range(1,clim+1):
        rows = {j:[(r,correction(a,c,r,q,m)) for r in range(-rlim,rlim+1) if r%11==j] for j in range(1,11)}
        for u in range(-55,56):
            if (11*c+u)%9: continue
            crosses = [next(((r,f,g) for (r,f),(_,g) in zip(row,row[1:]) if u+f>0>u+g),None) for row in rows.values()]
            if all(crosses):
                print(a,c,u,crosses)

for a in range(2,10):
    search(a,200,77)
