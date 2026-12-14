import Rule30.QuickTwentyLatch

/-!
Exactly one latch per cycle. The ten-bit certificate covers the
entire light cone of each payload and the two gate inputs.
-/
namespace Rule30.Quick.Twenty
open Pace (Active)

def choose (x : Nat) : Index :=
  let y := word x 4%64
  if y=15 then 0 else if y=23 then 1 else if y=55 then 2 else
  if word x 5%8=6 then 3 else if word x 7%8=0 then 4 else 5

abbrev Claim (x : Nat) :=
  value (choose x)=Pace.result x ∧
  ∀ i : Index, word x (stage i)%2^width i=bits i ↔ i=choose x

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
private theorem finite : ∀ j : Fin 256, Claim (4*j.val+3) := by decide +kernel

variable {x : Nat}

theorem valid (h : Active x) : Claim x := by
  let y := x%1024
  have a : Agree x y 10 := Agree.truncate x 10
  have b : y%4=3 := by
    have e : Agree x 3 2 := by
      intro i l
      match i with
      | 0 => exact h.2
      | 1 => exact h.1.1.trans h.2
    have p : x%4=3 := equal_mod e
    unfold y
    omega
  have d : y<1024 := Nat.mod_lt _ (by decide)
  have v := finite ⟨y/4,by omega⟩
  change Claim (4*(y/4)+3) at v
  rw [show 4*(y/4)+3=y by omega] at v
  have r (t l : Nat) (e : l+t≤10) : word x t%2^l=word y t%2^l :=
    equal_mod (Decade.agree (x:=x) (y:=y) (n:=l) (t:=t)
      schedule (fun j z => a j (by omega)))
  have c : choose x=choose y := by
    have e : word x 4%64=word y 4%64 := r 4 6 (by decide)
    have f : word x 5%8=word y 5%8 := r 5 3 (by decide)
    have g : word x 7%8=word y 7%8 := r 7 3 (by decide)
    unfold choose
    rw [e,f,g]
  unfold Claim
  rw [c]
  constructor
  · have q := a.sweep (t:=1) (n:=9)
    unfold Pace.result Pace.firstBit Pace.secondBit
    rw [q 2 (by decide),q 3 (by decide)]
    exact v.1
  intro i
  rw [r _ _ (bounds i).2.2.2.1]
  exact v.2 i

theorem selected (h : Active x) (t : Nat) (i : Index) :
    (latch i).fires (run (row x) t) ↔ t%20=stage i ∧ i=choose (round x (t/20)) := by
  rw [marked h.1,(valid (active h _)).2]

theorem unique (h : Active x) (k t : Nat) (i : Index) (l : t<20) :
    (latch i).fires (run (row x) (20*k+t)) ↔ t=stage i ∧ i=choose (round x k) := by
  rw [selected h,show (20*k+t)%20=t by omega,show (20*k+t)/20=k by omega]

theorem seen (h : Active x) (k : Nat) :
    let i := choose (round x k)
    (latch i).fires (run (row x) (20*k+stage i)) := by
  dsimp only
  rw [unique h _ _ _ (by have := bounds (choose (round x k));omega)]
  exact ⟨rfl,rfl⟩

end Rule30.Quick.Twenty
