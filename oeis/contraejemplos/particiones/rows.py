from itertools import count
def collect(n):
    witness={}
    def visit(rem,lo,bits,ys):
        if rem>=lo:
            terminal=bits|(bits<<rem)
            k=terminal.bit_count()-1
            if k not in witness:
                witness[k]=ys+(rem,)
        if len(witness)==n:return
        for x in range(lo,rem//2+1):
            visit(rem-x,x,bits|(bits<<x),ys+(x,))
    visit(n,1,1,())
    print(n,'missing',sorted(set(range(1,n+1))-set(witness)),flush=True)
    if len(witness)==n:
        print(witness,flush=True)
for n in [60,84,132]:collect(n)
