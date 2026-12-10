#!/usr/bin/env python3
"""Independent exact-integer check of the quadtree proposition used by Lean.

Unlike the original Voronoi script, this uses integer dyadic boxes and tests
one disk per box.  It should report exactly 120 PASS, 9156 accepted leaves,
maximum depth 10.  This is NOT a replacement for Lean proof elaboration.
"""
from itertools import combinations

A = [(399,148), (811,190), (71,484), (545,565), (979,648), (235,871), (735,957)]
B = [(811,803), (811,409), (249,113), (387,467), (82,740), (749,106), (394,853)]
C = [(127,764), (133,239), (534,940), (523,542), (514,48), (932,749), (906,237)]

def symmetry(p,k):
    x,y=p
    return [(x,y),(1000-y,x),(1000-x,1000-y),(y,1000-x),
            (1000-x,y),(1000-y,1000-x),(x,1000-y),(y,x)][k]

layouts = [[symmetry(p,k) for p in base]
           for base,n in [(A,4),(B,8),(C,4)] for k in range(n)]
assert len(layouts)==16 and all(len(L)==7 for L in layouts)

def deviation(s,i,c):
    return max(abs(1000*i-c*s),abs(1000*(i+1)-c*s))

def fits(box,center):
    s,i,j=box
    cx,cy=center
    dx=deviation(s,i,cx)
    dy=deviation(s,j,cy)
    return 25*(dx*dx+dy*dy) <= 1371**2*s*s

def covers(box,centers,fuel):
    global total_leaves,max_depth
    if any(fits(box,c) for c in centers):
        total_leaves+=1
        max_depth=max(max_depth,10-fuel)
        return True
    if not fuel:
        return False
    s,i,j=box
    for ii,jj in ((2*i,2*j),(2*i+1,2*j),(2*i,2*j+1),(2*i+1,2*j+1)):
        if not covers((2*s,ii,jj),centers,fuel-1):
            return False
    return True

total_leaves=0
max_depth=0
for k,(i,j) in enumerate(combinations(range(16),2),1):
    assert covers((1,0,0), layouts[i]+layouts[j], 10), (i,j)
    print(f"PASS pair {i+1:2d},{j+1:2d}")
assert total_leaves==9156, total_leaves
assert max_depth==10, max_depth
print(f"ALL 120 PAIRS PASS | terminal boxes: {total_leaves} | max depth: {max_depth}")
