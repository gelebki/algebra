"""Interval extension audit (task 4).  From U (all n <= U are sums of at most s tetrahedral numbers), take the largest
j with j(j+1)/2 <= U+1; then every n <= U + Q(j+1) is a sum of at most s+1, where Q(j+1) = j(j+1)(j+2)/6 = C(j+2,3).
(Gaps between consecutive tetrahedral numbers Q(i+1)-Q(i) = i(i+1)/2 <= U+1 for i <= j, so for n <= U + Q(j+1)
take the largest Q(i) <= n with i <= j+1; then 0 <= n - Q(i) <= U.)"""
from math import isqrt
def step(U):
    j=(isqrt(8*(U+1)+1)-1)//2
    while (j+1)*(j+2)//2<=U+1: j+=1
    while j*(j+1)//2>U+1: j-=1
    return j, U+j*(j+1)*(j+2)//6
U5=470000000000000000000
j6,U6=step(U5); j7,U7=step(U6)
print("five  (Lin et al., published computation):", U5)
print("six   :", U6, " (j =", j6, ")")
print("seven :", U7, " (j =", j7, ")")
print("match expected six  :", U6==4803309045282974561891569969845)
print("match expected seven:", U7==4962545917459763548345479408217967022324565755)
# kernel-checked chain in the repository (SevenRange.lean): five_upto 1006761030 -> six_upto -> seven_upto
print("Lean seven_upto bound:", 27548634627361340462)
