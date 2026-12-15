import Rule30.CompassBellApertureReuseCircuit

/-!
The first gate, the recovered copy of x, and the subsequent gate
all affect the decision. The answer travels an arbitrary distance
to the same alarm at sites 0 and 1. A single change at tick three
can turn a report into permanent silence, or the reverse.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reuse

open Watched (alarm)
open Watched.Control (Gap First probe input)
open Watched.Control.Store (Held)
open Watched.Control.Twelve

def code (n : Nat) : Encoding :=
  Watched.Control.encoding (fun _ => Cargo.instructions (depth n) probe)
    (fun w => pack (depth n+2)
      (payload (w[0]?.getD false) (w[1]?.getD false) (w[2]?.getD false)))

theorem installed (n : Nat) (x y z : Bool) :
    (code n).row [x,y,z]=row n x y z :=
  Cargo.fixed_program (fun _ => depth n) (fun _ => depth n)
    (fun w => payload (w[0]?.getD false) (w[1]?.getD false) (w[2]?.getD false))
    (fun _ => []) [x,y,z]

theorem literals (n : Nat) (x y z : Bool) :
    let u := row n x y z
    Watched.flip u (site n 19)=row n (!x) y z ∧
    Watched.flip u (site n 13)=row n x (!y) z ∧
    Watched.flip u (site n 21)=row n x y (!z) := by
  have c : ∀ p q r : Bool,
      send p q r ^^^ 2^19=send (!p) q r ∧
      send p q r ^^^ 2^13=send p (!q) r ∧
      send p q r ^^^ 2^21=send p q (!r) := by decide +kernel
  obtain ⟨a,b,d⟩ := c x y z
  unfold send at a b d
  simp only [row,start,edit,a,b,d,and_self]

def Routed (s : Row) (t : Nat) (q : Bool) :=
  ∃ w, Held w q ∧ Gap s t (input probe w)

def Decision (s : Row) (t : Nat) (q : Bool) :=
  run s t 2=q ∧ if q then First s (t+1) else ¬alarm.eventually s

theorem Routed.decision {s : Row} {t : Nat} {q : Bool} (h : Routed s t q) :
    Decision s t q := by
  obtain ⟨_,u,g⟩ := h
  refine ⟨by rw [g.eq];exact Watched.Control.Store.stored _ u,?_⟩
  cases q
  · exact mt g.eventual.mp (Watched.Control.skip u.value)
  exact g.completes (n:=1) (Watched.Control.take u.value)

theorem route (n : Nat) (x y z a b g : Bool) :
    Routed (secondTrial n x y z a b g) (60*n+114) (result x y z a b g) := by
  rw [staged]
  obtain ⟨s,o,v⟩ := local_result x y z a b g
  obtain ⟨w,r,u⟩ := receive n o v
  rw [show 60*n+114=3*8+(60*n+90) by omega]
  exact ⟨w,r,(crossing n 0 s).trans u⟩

theorem earlier (n : Nat) (x y z a g : Bool) :
    Routed (firstTrial n x y z a g) (60*n+117) (result x y z a false g) := by
  have r : secondTrial n x y z a false g=run (firstTrial n x y z a g) 3 := by
    cases g <;> rfl
  obtain ⟨w,p,u⟩ := route n x y z a false g
  have e := branch n x y z a g
  rw [r,e.eq] at u
  rw [show 60*n+117=3+(60*n+114) by omega]
  exact ⟨w,p,e.trans u⟩

theorem normal (n : Nat) (x y z : Bool) :
    Routed (row n x y z) (60*n+120) (mark x y z) := by
  obtain ⟨w,p,u⟩ := earlier n x y z false false
  rw [standard] at p
  have e := initial n x y z
  rw [show firstTrial n x y z false false=run (row n x y z) 3 by rfl,e.eq] at u
  rw [show 60*n+120=3+(60*n+117) by omega]
  exact ⟨w,p,e.trans u⟩

theorem alarm_iff (n : Nat) (x y z : Bool) :
    alarm.eventually ((code n).row [x,y,z]) ↔ x=y ∧ y≠z := by
  rw [installed,←criterion]
  have e := (normal n x y z).decision.2
  cases a : mark x y z <;> rw [a] at e
  · exact iff_of_false e (by decide)
  exact iff_of_true ⟨_,e.1⟩ rfl

/-- The gate switches are independent. A and B can be toggled
separately or together. Their edited values reach the NOR and the
receiver exactly as in the unedited Boolean formula. -/
theorem switches (n : Nat) (x y z a b : Bool) :
    Decision (secondTrial n x y z a b false) (60*n+114) (joined x y z a b) :=
  (route n x y z a b false).decision

/-- Change the recovered literal at tick three, not either gate. -/
theorem recovered (n : Nat) (x y z : Bool) :
    let u := Watched.flip (run (row n x y z) 3) (site n 18)
    u (site n 16)=(x ^^ y) ∧ u (site n 18)=(!x) ∧
    run u 3 (site n 21)=(!((!x) ^^ z)) ∧
    Decision u (60*n+117) ((!(x ^^ y)) && ((!x) || z)) := by
  have e := comparison n x y z false true
  dsimp only at e
  rw [Bool.xor_true] at e
  have f := e.2.2
  rw [e.2.1] at f
  exact ⟨by simpa [gateA] using e.1,e.2.1,f,(earlier n x y z false true).decision⟩

theorem reversed (n : Nat) (z : Bool) :
    let s := row n true true z
    alarm.eventually (Watched.flip (run s 3) (site n 18)) ↔ ¬alarm.eventually s := by
  have a := (normal n true true z).decision.2
  have b := (recovered n true true z).2.2.2.2
  cases z
  · exact iff_of_false b (fun q => q ⟨_,a.1⟩)
  exact iff_of_true ⟨_,b.1⟩ a

end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reuse
