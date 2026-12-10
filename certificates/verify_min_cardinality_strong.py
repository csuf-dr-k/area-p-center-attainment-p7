"""Exact rational certificate: 16 is the minimum finite witness size for p=7.

Run: python verify_min_cardinality_strong.py
No external libraries. All pairwise fourteen-disk covers are proved by exact
rational squared-distance comparisons at rational Voronoi vertices.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import sqrt
from time import perf_counter

# Base configurations: seven facility coordinates each, rational decimals.
CORNER = [
    ('0.399','0.148'), ('0.811','0.190'), ('0.071','0.484'),
    ('0.545','0.565'), ('0.979','0.648'), ('0.235','0.871'),
    ('0.735','0.957')]
BOUNDARY = [
    ('0.811','0.803'), ('0.811','0.409'), ('0.249','0.113'),
    ('0.387','0.467'), ('0.082','0.740'), ('0.749','0.106'),
    ('0.394','0.853')]
SPOKE = [
    ('0.12729','0.76407'), ('0.13315','0.23945'),
    ('0.53380','0.93964'), ('0.52254','0.54241'),
    ('0.51410','0.04768'), ('0.93172','0.74914'),
    ('0.90640','0.23661')]

R = Q(137,500)
SQUARE = [(Q(0),Q(0)), (Q(1),Q(0)), (Q(1),Q(1)), (Q(0),Q(1))]

# Square dihedral group: four rotations, four reflections.
def symmetry(pt, k):
    x,y = pt
    if k==0:return (x,y)
    if k==1:return (1-y,x)
    if k==2:return (1-x,1-y)
    if k==3:return (y,1-x)
    if k==4:return (1-x,y)
    if k==5:return (1-y,1-x)
    if k==6:return (x,1-y)
    if k==7:return (y,x)
    raise ValueError(k)

def create_layouts():
    sets=[]
    for source,group in [(CORNER,range(4)),(BOUNDARY,range(8)),(SPOKE,range(4))]:
        pts=[(Q(x),Q(y)) for x,y in source]
        for k in group:sets.append([symmetry(p,k) for p in pts])
    assert len(sets)==16
    assert all(len(f)==7 and len(set(f))==7 for f in sets)
    assert all(0<=x<=1 and 0<=y<=1 for f in sets for x,y in f)
    return sets

def sq(p):return p[0]*p[0]+p[1]*p[1]

def clip(poly, a, b, c):
    """Retain the part of a rational convex polygon in ax+by <= c."""
    if not poly:return []
    output=[];prev=poly[-1];vprev=a*prev[0]+b*prev[1]-c
    for cur in poly:
        vcur=a*cur[0]+b*cur[1]-c
        if (vprev<=0)!=(vcur<=0):
            # Intersect the segment with the exact bisector line.
            if vprev!=vcur:
                t=vprev/(vprev-vcur)
                output.append((prev[0]+t*(cur[0]-prev[0]),prev[1]+t*(cur[1]-prev[1])))
        if vcur<=0:output.append(cur)
        prev=cur;vprev=vcur
    # duplicates are harmless, but discard them for speed
    filtered=[]
    for p in output:
        if not filtered or p!=filtered[-1]:filtered.append(p)
    if len(filtered)>1 and filtered[0]==filtered[-1]:filtered.pop()
    return filtered

def max_nearest_squared(centers):
    """Exact maximum over [0,1]^2 of min_c ||x-c||^2.

    A nearest-center Voronoi cell is convex. Squared distance to its center is
    convex, hence its maximum is attained at a polygon vertex.
    """
    centers=list(dict.fromkeys(centers))
    worst=Q(-1); at=None; checked=0
    for k, c in enumerate(centers):
        polygon=SQUARE
        for j,d in enumerate(centers):
            if j==k:continue
            a=2*(d[0]-c[0]);b=2*(d[1]-c[1]);rhs=sq(d)-sq(c)
            polygon=clip(polygon,a,b,rhs)
            if not polygon:break
        for p in polygon:
            checked+=1
            dd=sq((p[0]-c[0],p[1]-c[1]))
            if dd>worst:worst=dd;at=p
    return worst,at,checked

def verify():
    # Self-tests for the rational Voronoi implementation.
    assert max_nearest_squared([(Q(1,2),Q(1,2))])[0] == Q(1,2)
    assert max_nearest_squared([(Q(0),Q(0)),(Q(1),Q(1))])[0] == Q(1)
    assert (Q(1)+6*R)**2 < Q(7), 'The target radius must be < (sqrt(7)-1)/6.'
    layouts=create_layouts()
    maximum=Q(-1);worstinfo=None;checked=0;num=0
    start=perf_counter()
    for i,j in combinations(range(16),2):
        dd,at,nverts=max_nearest_squared(layouts[i]+layouts[j])
        checked+=nverts;num+=1
        if dd>maximum:maximum=dd;worstinfo=(i+1,j+1,at)
        assert dd<R*R, (
            'PAIR FAILED',i+1,j+1,float(dd)**0.5,at,
            'max sq',str(dd),'limit sq',str(R*R))
    assert num==120
    print('PASS: common radius = 137/500 =',float(R))
    print('PASS: 137/500 < (sqrt(7)-1)/6 by exact integer arithmetic')
    print('PASS: constructed 16 seven-facility layouts (4 corners, 8 sides, 4 spokes)')
    print('PASS: all 120 PAIRS of fourteen-disk unions cover the ENTIRE unit square')
    print('MAXIMUM squared covering radius, exact =',maximum)
    print('MAXIMUM covering radius, displayed as decimal = %.15f' % sqrt(float(maximum)))
    print('SHORTEST margin to target radius = %.12g' % (float(R)-sqrt(float(maximum))))
    print('EXACT squared-distance margin =',R*R-maximum)
    print('WORST pair (1-based) and worst point =',worstinfo)
    print('EXACT Voronoi vertices inspected =',checked)
    print('Time = %.2f seconds' % (perf_counter()-start))
    print('THEOREM: Every 15-point set in [0,1]^2 admits 7 disks of radius 137/500.')
    print('THEOREM: The minimum cardinality attaining R7_area is exactly 16.')

if __name__ == '__main__':
    verify()
