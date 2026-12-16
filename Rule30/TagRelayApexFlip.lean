import Rule30.TagRelayApexFlipCheck
import Rule30.TagRelayApexReturn
import Rule30.TagRelayApexSeven
import Rule30.RecurrentWrite

/-! Complement a single site in the received message. The landing command,
all later commands and the readout stay unchanged. No eastern guard is
required at the source, message or return. -/
namespace Rule30.TagRelay.Apex.Flip
open HiddenTile HiddenTile.Holly
open HiddenTile.Holly.Home.Sixteen (Nibble Ready phase span code)
open Routing.Op (LeftEq)
open Rule30.Packet (Has)
open Fir (view)
open Recurrent (toggle)

variable {x y : Row} {i : Nibble} {k : Nat}

theorem landed (g : LeftEq x (supply y)) (h : Has x 0 38 (message i)) :
    Ready (view (run (toggle x 0) 260) (-109)) y (alternate i) := by
  apply received_edit
  · intro j l
    rw [toggle,if_neg (by omega)]
    exact g j l
  exact Recurrent.changed h 0

def date (k : Nat) := 16432+70*k
def site (k : Nat) : Int := 109+7*↑k
def edit (x : Row) (k : Nat) : Row := toggle (run x (date k)) (site k)
def remaining (k : Nat) := 260+16*k

theorem single (x : Row) (k : Nat) (j : Int) :
    edit x k j ≠ run x (date k) j ↔ j=site k :=
  Recurrent.toggle_one _ _ _

theorem time (k : Nat) : date k+remaining k=period k := by
  unfold date remaining period
  omega

theorem received (g : Ready x (issue k y) i) :
    LeftEq (view (run x (date k)) (site k)) (supply (carry k y)) ∧
    Has (view (run x (date k)) (site k)) 0 38 (message i) := by
  have h := message_at (y:=supply (carry k y)) g (far k)
  rwa [show 3522+10*distance k=date k by unfold date distance; omega,
    show (distance k:Int)-1182=site k by unfold site distance; omega] at h

theorem returned (g : Ready x (issue k y) i) :
    Ready (run (edit x k) (remaining k)) y (phase (alternate i) k) := by
  have v := received g
  have a := landed v.1 v.2
  have e : toggle (view (run x (date k)) (site k)) 0=view (edit x k) (site k) := by
    funext j
    simp [toggle,view,edit,show site k+j=site k ↔ j=0 by omega]
  rw [e] at a
  have b := Home.Sixteen.Ready.after (k:=k) (y:=y) a
  have f : Home.Sixteen.orbit (view (run (view (edit x k) (site k)) 260) (-109)) k=
      run (edit x k) (remaining k) := by
    funext j
    rw [Home.Sixteen.orbit,Fir.view_run,Fir.view_run,Fir.view_run,←run_add,view,view,view]
    congr 1 <;> simp only [remaining,site] <;> omega
  rwa [f] at b

theorem fixed (g : Ready x (issue 0 y) i) :
    Ready (run (edit x 0) 260) y (alternate i) := by
  have h := returned g
  rwa [show remaining 0=260 by rfl,phase] at h

theorem fixed_single (g : Ready x (issue 0 y) i) :
    Ready (run (toggle (run x 16432) 109) 260) y (alternate i) := by
  have h := fixed g
  rwa [edit,show date 0=16432 by rfl,show site 0=109 by rfl] at h

/-- No starting phase is insensitive to this change. Two fixed taps
on the landing row witness every difference. -/
theorem visible (g : Ready x (issue 0 y) i) :
    (run x 16692 9, run x 16692 12) ≠
    (run (edit x 0) 260 9, run (edit x 0) 260 12) := by
  have taps (z : Row) (j : Nibble) (h : Ready z y j) :
      (z 9,z 12)=((code j).testBit 9,(code j).testBit 12) := by
    have a : 12<span j := (by decide +kernel : ∀v : Nibble, 12<span v) j
    exact Prod.ext (h.word 9 (by omega)).symm (h.word 12 a).symm
  rw [taps _ _ (Apex.fixed g),taps _ _ (fixed g)]
  exact (by decide +kernel : ∀v : Nibble,
    ((code (arrive v)).testBit 9,(code (arrive v)).testBit 12) ≠
    ((code (alternate v)).testBit 9,(code (alternate v)).testBit 12)) i

theorem ordinary_five (i : Nibble) : arrive i=5 ↔ i=11 := by
  decide +revert +kernel

theorem alternate_five (i : Nibble) : alternate i=5 ↔ i=0 ∨ i=4 ∨ i=13 := by
  decide +revert +kernel

/-- The final launch hears the changed state. These equivalences hold
at every nonnegative time after the return, including arbitrarily late
times on the silent branch. -/
theorem sensor_pair (g : Ready x (issue 0 Fixed.lower) i) (t : Nat) :
    (run x (16692+t) sensor≠Fixed.baseline t ↔ i=11 ∧ t=2115) ∧
    (run (edit x 0) (260+t) sensor≠Fixed.baseline t ↔
      (i=0 ∨ i=4 ∨ i=13) ∧ t=2115) := by
  rw [run_add,run_add (edit x 0),Fixed.changed (Apex.fixed g),ordinary_five,
    Fixed.changed (fixed g),
    alternate_five]
  exact ⟨Iff.rfl,Iff.rfl⟩

private theorem unequal (a b c : Bool) : a≠b ↔ (a≠c ∧ ¬b≠c) ∨ (¬a≠c ∧ b≠c) := by
  decide +revert

theorem alarm_pair (g : Ready x (issue 0 Fixed.lower) i) (t : Nat) :
    (Fixed.alarm (run x 16692) t=true ↔ i=11 ∧ t=2109) ∧
    (Fixed.alarm (run (edit x 0) 260) t=true ↔
      (i=0 ∨ i=4 ∨ i=13) ∧ t=2109) := by
  rw [Fixed.detects (Apex.fixed g),Fixed.detects (fixed g),ordinary_five,alternate_five]
  exact ⟨Iff.rfl,Iff.rfl⟩

private theorem separated (i : Nibble) (b : Bool) :
    ((i=11 ∧ b=true) ∧ ¬((i=0 ∨ i=4 ∨ i=13) ∧ b=true)) ∨
      (¬(i=11 ∧ b=true) ∧ ((i=0 ∨ i=4 ∨ i=13) ∧ b=true)) ↔
        (i=0 ∨ i=4 ∨ i=11 ∨ i=13) ∧ b=true := by
  decide +revert +kernel

theorem sensor_changed (g : Ready x (issue 0 Fixed.lower) i) (t : Nat) :
    run x (16692+t) sensor≠run (edit x 0) (260+t) sensor ↔
      (i=0 ∨ i=4 ∨ i=11 ∨ i=13) ∧ t=2115 := by
  obtain ⟨a,b⟩ := sensor_pair g t
  rw [unequal _ _ (Fixed.baseline t),a,b]
  simpa only [decide_eq_true_eq] using separated i (decide (t=2115))

end Rule30.TagRelay.Apex.Flip
