import Rule30.WatchHeadRefundGrowth

/-!
A pair of ordinary inputs differs in exactly one logical reservation.
Any higher data are allowed. Both amount pairs go from (b,b) to
(b+1,b) in the first block. In the second, the written record picks
which of the two amounts changes. No experimental changes are needed.
-/
namespace Rule30.HeadRefund
open HeadSlots (State free)
open HeadRates (shift)
open Ruler (frame)

def field (h : Nat) (q : Bool) := 4*h+(!q).toNat
def entry (b h : Nat) (q : Bool) := seed b 0 (field h q)

theorem first (h : Nat) (q : Bool) :
    let s := start 0 (field h q)
    s.slots=8*h+1+2*(!q).toNat ∧
      free s.slots=(if q then 1 else 2) := by
  dsimp only
  have e : (start 0 (field h q)).slots=8*h+1+2*(!q).toNat := by
    simp only [start,field,show 2^(0+1)=2 by decide];omega
  refine ⟨e,?_⟩
  rw [e,free]
  cases q with
  | false =>
    rw [show 8*h+1+2*(!false).toNat+1=2^2*(2*h+1) by simp;omega,HeadSlots.least]
    rfl
  | true =>
    rw [show 8*h+1+2*(!true).toNat+1=2^1*(2*(2*h)+1) by simp;omega,HeadSlots.least]
    rfl

theorem sameHigh (h k : Nat) (g : 3≤k) (q : Bool) :
    (start 0 (field h q)).slots.testBit k=h.testBit (k-3) := by
  rw [(first h q).1,show 8*h+1+2*(!q).toNat=2^3*h+(1+2*(!q).toNat) by
    rw [show 2^3=8 by decide];omega,
    Nat.testBit_two_pow_mul_add h (by cases q <;> decide),if_neg (by omega)]

theorem separate (b h t : Nat) :
    let x := frame (entry b h true) t
    let y := frame (entry b h false) t
    x 26≠y 26 ∧ ∀ j,26<j → j<372 → x j=y j := by
  let n := tag b 0 (field h true)
  let m := tag b 0 (field h false)
  have z := HeadSlots.compare n m (8*h+1) 1 t
  dsimp only at z ⊢
  rw [(oneRay n).2] at z
  have a (q : Bool) : (start 0 (field h q)).phase=8*h+1+2*(!q).toNat := by
    rw [State.phase,(first h q).1,show (start 0 (field h q)).gap=0 from rfl]
    simp
  rw [entry,entry,seed,seed,a,a]
  exact z

theorem choices (b h : Nat) (q : Bool) :
    let s := start 0 (field h q)
    let n := tag b 0 (field h q)
    let x := entry b h q
    let t := turn s
    let w := turn t
    let g := if q then b+1 else b
    Machine x 0 n s ∧ u n s=b ∧ v n s=b ∧
      Machine (run x 46) 46 n t ∧ u n t=b+1 ∧ v n t=b ∧
      run x 46 71=q ∧
      Machine (run x 92) 92 n w ∧ u n w=g ∧ v n w=g ∧
      (∀ k,3≤k → w.slots.testBit k=h.testBit (k-3)) := by
  obtain ⟨a,l,d,_⟩ := initial b 0 (field h q)
  rw [show fee 0=0 by decide,Nat.add_zero] at l
  have z := a.step.step
  rw [←run_add] at z
  obtain ⟨f,_,m,u0,v0⟩ := a.valid.issue rfl
  have i := (first h q).2
  have r := (a.changed rfl).2.1
  rw [i] at r
  have k : (decide ((if q then 1 else 2)=1))=q := by cases q <;> decide
  rw [k] at r
  rw [i,show fee (if q then 1 else 2)=1 by cases q <;> decide,l] at u0
  rw [d] at v0
  rw [i] at m
  have e := (f.finish (by cases q <;> simp_all)).2.2
  refine ⟨a,l,d,a.step,u0,v0,r,z,?_,?_,?_⟩
  · rw [m,u0,v0] at e
    cases q <;> simp_all
  · rw [m,v0] at e
    cases q <;> simp_all
  intro j hj
  rw [a.valid.final rfl,i,if_neg (by cases q <;> simp <;> omega)]
  exact sameHigh _ _ hj _

end Rule30.HeadRefund
