import Rule30.MovingReelDifference

/-! The register sends a probe down an arbitrary row of binary
contacts and takes its parity back to the original three sites.
A single change at the sensor reports disagreement with the seed. -/
namespace Rule30.MovingReel
open CyclicScan

def railParity : List Bool → Bool
  | [] => false
  | b::p => b ^^ railParity p

def sumStep (z : Twin.Bits) : Twin.Bits := (z.1==z.2,true)
def selected (s : Register) := s.tally.1==s.tally.2

variable {f : Twin.Update} {p : List Bool} {x : Row} {s : Register}

theorem coming.bit (p : List Bool) (v : Bool) :
    coming p (showBit v)=showBit (v ^^ railParity p) := by
  induction p generalizing v with
  | nil => cases v <;> rfl
  | cons b p ih =>
    rw [railParity,show coming (b::p) (showBit v)=coming p (readPort (showBit v) b) by rfl,
      readPort.bit,ih,Bool.xor_assoc]

theorem coming.zero (p : List Bool) (g : s.c=false) (h : true ∈ p) :
    coming p s=showBit (railParity p) := by
  induction p with
  | nil => simp at h
  | cons b p ih =>
    rw [railParity,show coming (b::p) s=coming p (readPort s b) by rfl]
    cases b with
    | false => simpa [readPort] using ih (by simpa using h)
    | true =>
      rw [readPort,if_pos rfl,g,coming.bit]
      rfl

theorem selected.save (v : Bool) : selected (save v)=v := by decide +revert
theorem selected.show (v : Bool) : selected (showBit v)=v := by decide +revert
theorem selected.answer (s : Register) (h : s.a=false) : selected s=s.answer := by
  cases s;decide +revert

theorem sumStep.visible (s : Register) : (s.advance sumStep).a=(!selected s) := by
  cases s;decide +revert

theorem sumStep.out (s : Register) : (s.advance sumStep).c=false := by
  cases s;decide +revert

theorem progress.parity (p : List Bool) (h : true ∈ p) (s : Register) (k : Nat) :
    progress sumStep p s (k+1)=showBit (railParity p) := by
  rw [progress,returning,coming.zero _ (sumStep.out _) h]

theorem Yard.parity (g : Yard x sumStep p s) (h : true ∈ p) (k : Nat) (i : Fin 3) :
    run x (duration p*(k+1)) i.val=railParity p := by
  have u := (g.each (k+1)).2
  rw [progress.parity _ h] at u
  have b (v : Bool) (j : Fin 3) :
      (pins (showBit v).a (showBit v).b (showBit v).c).testBit j.val=v := by decide +revert
  have z := u i.val i.isLt
  rw [Int.zero_add,b _ i] at z
  exact z.symm

theorem Yard.answers (g : Yard x sumStep p s) (h : true ∈ p) (t : Nat) :
    MovingReel.changed p (run x t) ↔ t=1589 ∧ selected s≠railParity p := by
  rw [g.changed]
  have on (k : Nat) : lit sumStep p s (k+1)=(!railParity p) := by
    rw [lit,progress.parity _ h,sumStep.visible,selected.show]
  have init : lit sumStep p s 0=(!selected s) := sumStep.visible _
  constructor
  · rintro ⟨k,rfl,e⟩
    rw [on] at e
    cases k with
    | zero => simpa [init] using e
    | succ k => exact absurd (on k) e
  rintro ⟨rfl,w⟩
  exact ⟨0,by simp,by simpa [init,on] using w⟩

theorem yard.check (p : List Bool) (h : true ∈ p) (b c : Bool) (e : Row) (t : Nat) :
    let x := yard sumStep p ⟨false,b,c⟩ e
    changed p (run x t) ↔ t=1589 ∧ run x 14 (-6)≠railParity p := by
  let g := yard.installed sumStep p ⟨false,b,c⟩ e
  dsimp only
  rw [g.answers h,selected.answer _ rfl,g.trip.result.1]

end Rule30.MovingReel
