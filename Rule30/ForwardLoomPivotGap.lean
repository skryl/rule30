import Rule30.ForwardLoomPivotAges

/-! Every off-diagonal trial has a distinct dyadic order. This
lets a single rate work for all diagonal and off-diagonal pairs. -/
namespace Rule30.ForwardLoom.Pivot
open Rotor.Front.Pair.Compass.Pulse (Word)
open Rotor.Front.Pair.Compass.Queue (launch body limit twice)
open Spark.Source (group groupSize U V tape join gap)

variable (n : Nat) {i j : Nat} {s : Bits}

theorem common (l : i≤n) (b : j<i) :
    let a := group true (boundary n j)
    ∃u v,tail n i j=a++(V++u) ∧ tail n i i=a++(U++v) := by
  have t : boundary n j<boundary n i := by
    have := ascending b;have := Nat.two_pow_pos j
    unfold boundary level;omega
  have g : boundary n i≤18*scale n := by
    have := le n l;unfold boundary level;omega
  let r := 18*scale n-boundary n j
  let d := boundary n i-boundary n j
  refine ⟨group false (r-1)++endRun i,
    group true (d-1)++group false (18*scale n-boundary n i)++endRun i,?_,?_⟩
  · rw [tail,core,tape,show 18*scale n-boundary n j=(r-1)+1 by unfold r;omega,
      group.eq_2,List.append_assoc,List.append_assoc];rfl
  rw [tail,core,tape,show boundary n i=boundary n j+((d-1)+1) by unfold d;omega,join,
      group.eq_2,List.append_assoc,List.append_assoc,List.append_assoc,List.append_assoc]
  rfl

theorem small (l : i≤n) (b : j<i) : order n i j+6≤3*index n := by
  have := le n (Nat.le_trans (Nat.le_of_lt b) l)
  have := pos n
  unfold order span count boundary level index
  omega

theorem rowOrder (l : i≤n) {r k : Nat} (b : j<i) (e : r<i) :
    order n i j<order n r k := by
  have := ascending b
  have := ascending e
  have := le n l
  have := le n (Nat.le_trans (Nat.le_of_lt e) l)
  have := Nat.two_pow_pos k
  unfold order span count boundary level
  omega

theorem colOrder (i : Nat) {k : Nat} (b : j<k) : order n i j<order n i k := by
  have := ascending b
  have := Nat.two_pow_pos j
  unfold order boundary level;omega

private theorem residue (a h r s t : Nat) (b : 2^(h+6)∣t)
    (u : r%64=0) (v : s%64=7) (e : a+2^h*r=t+2^h*s) :
    ∃z,a=2^h*z ∧ z%64=7 := by
  obtain ⟨k,rfl⟩ := b
  rw [Nat.pow_add,show 2^6=64 by decide,Nat.mul_assoc,←Nat.mul_add] at e
  have g : r≤64*k+s := Nat.le_of_mul_le_mul_left (by omega) (Nat.two_pow_pos h)
  exact ⟨64*k+s-r,by rw [Nat.mul_sub];omega,by omega⟩

theorem logical (h : valid n i s) (l : i≤n) (b : j<i) :
    ∃z,launch 0 (input n i j s)+age n i (pre s)=2^(order n i j)*z ∧ z%64=7 := by
  obtain ⟨u,v,f,g⟩ := common n l b
  have d := gap (pre s++group true (boundary n j)) u v
  have p : limit 0 (pre s++group true (boundary n j))+1=order n i j := by
    rw [limit,List.length_append,width n h,groupSize,order];omega
  dsimp only at d
  rw [p,List.append_assoc,List.append_assoc (pre s) (group true (boundary n j)) (U++v),
    ←f,←g] at d
  apply residue _ _ (32*body v) (7+32*body u) (2^(3*index n)) (Nat.pow_dvd_pow _ (small n l b))
  · have := twice v;omega
  · have := twice u;omega
  have a := legal n h l
  rw [Rotor.Front.Pair.Compass.Queue.vacant,full,input] at a
  unfold input;omega

theorem physical (l : i≤n) (b : j<i) :
    ∃z,initial n i (tail n i j)+budget n=2^(order n i j)*z ∧ z%2=1 := by
  have h := canonical n i
  obtain ⟨z,a,f⟩ := logical n h l b
  have d := aligned n (width n h) l (tail n i j)
  have e := finish n (width n h) l
  have w := small n l b
  obtain ⟨y,g⟩ := Nat.pow_dvd_pow 2 (by omega : order n i j+1≤3*index n+4)
  rw [Nat.pow_succ 2 (order n i j),Nat.mul_assoc] at g
  unfold cycle at d
  unfold input at a
  exact ⟨2*y+z,by rw [Nat.mul_add];omega,by omega⟩

end Rule30.ForwardLoom.Pivot
