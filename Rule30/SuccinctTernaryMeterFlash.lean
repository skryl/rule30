import Rule30.SuccinctTernaryMeterCut
import Rule30.SuccinctTernaryMeterRun

/-!
One cell recognizes the first carry-two event on the entire stream.
On the four-record cycle it detects the first triple intersection,
including on inputs of unequal length. No horizon or termination
marker is required. Further arithmetic and accumulation continue.
-/
namespace Rule30.Succinct.Ternary
open RingScan
open ForwardLoom.Bobbin.Relay
open Rail.Profile.TwentyThree.ArrayBit.Parallel
open Field Field.Pair Field.Pair.Prime
open Rail.Profile.Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open SelectMap
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

namespace Meter

def flash (r : Int → Bool) (j q : Nat) :=
  let t := 116796+137904*j+12*q
  Rule30.run r t (↑t-↑(165293+195134*j:Nat))

theorem flashTime (s : Stream) (j q : Nat) :
    flash (start s) j q=
      steps (steps (steps (source s) (116794+137904*j)) (12*q)) 2 (165293+195134*j) := by
  rw [←steps_add,←steps_add,show 116794+137904*j+(12*q+2)=116796+137904*j+12*q by omega,
    ←RingScan.run_eq]
  simp only [flash,start,atTime,Cascade.frame,Int.zero_add]

theorem lit (s : Stream) (j : Nat) :
    flash (start s) j (hits s j)=decide (incoming s (j+1)=2) := by
  have m := (cutState s j).marker
  have y := cutBit (incoming s j) (s j)
  cases h : (pattern (label (incoming s j) (s j)))[2]? with
  | none => simp [h] at y
  | some r =>
    rw [h] at y
    have z := Option.some.inj (show some r.bit=some (decide (incoming s (j+1)=2)) from y)
    exact (flashTime s j _).trans ((Field.extract m _ h).trans z)

theorem unlit (s : Stream) (j q : Nat) (l : q<hits s j) :
    flash (start s) j q=false := by
  have h := (cutState s j).pulses
  rw [show hits s j=q+(1+(hits s j-q-1)) by omega] at h
  have m : Mark (steps (steps (source s) (116794+137904*j)) (12*q)) (165293+195134*j+1)
      (stack 1).reverse := ⟨h.split.2.split.1.future⟩
  exact (flashTime s j q).trans (Field.extract m 2 (q:=.cold) (by decide +kernel))

theorem selected (s : Stream) (j q : Nat) (h : q≤hits s j) :
    flash (start s) j q=true ↔ q=hits s j ∧ incoming s (j+1)=2 := by
  rcases Nat.eq_or_lt_of_le h with e|e
  · subst q
    simp [lit]
  simp [unlit s j q e,Nat.ne_of_lt e]

theorem absent (s : Stream) (j : Nat) :
    hits s j=0 ↔ ∀k<j,incoming s (k+1)≠2 := by
  induction j with
  | zero => simp [hits]
  | succ j ih =>
    rw [hits,(show ∀x y : Nat,x+y=0 ↔ x=0 ∧ y=0 by intro x y;omega),ih,Nat.forall_lt_succ_right]
    simp [flag]

theorem initialHit (s : Stream) (j : Nat) :
    flash (start s) j 0=true ↔ (∀k<j,incoming s (k+1)≠2) ∧ incoming s (j+1)=2 := by
  rw [selected _ _ _ (Nat.zero_le _),eq_comm (a:=0),absent]

namespace Cycle
variable (u v w : Word) (j : Nat)

theorem signal :
    flash (row u v w) (4*j+1) 0=true ↔
      (∀k<j,(u.bit k && v.bit k && w.bit k)=false) ∧
      u.bit j=true ∧ v.bit j=true ∧ w.bit j=true := by
  obtain ⟨_,e,h,_⟩ := transfer u v w j
  rw [installed,selected _ _ _ (Nat.zero_le _),h,eq_comm (a:=0),earlier,e]
  simp [and_assoc]

theorem unique (i : Nat) (hi : flash (row u v w) (4*i+1) 0=true)
    (hj : flash (row u v w) (4*j+1) 0=true) : i=j := by
  rw [signal] at hi hj
  rcases Nat.lt_trichotomy i j with e|e|e
  · have h := hj.1 i e
    simp [hi.2.1,hi.2.2.1,hi.2.2.2] at h
  · exact e
  have h := hi.1 j e
  simp [hj.2.1,hj.2.2.1,hj.2.2.2] at h

end Cycle
end Meter
end Rule30.Succinct.Ternary
