import Rule30.PentaFixed
import Rule30.PentaPhysical

/-! The moving empty sensor for the five-appendant compiler. The final
version fixes the table, its header and the observer for all programs. -/
namespace Rule30.Penta.Observer
open Rotor.Front.Pair.Compass.Queue
open TrackOrigin (literal)
set_option Elab.async false

variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem five :
    permanent (Five.source p) (Five.source p) (Five.input p s) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (permanent_iff ..).trans (Five.correct p s)

/-- Both the headered and shorter test installation serve the same
fixed table. For the shorter one the observer needs the whole table. -/
theorem universal (c : CTS.Program) :
    permanent c Fixed.source (Fixed.input p s) ↔ Halts (Two.step p) (Two.stopped p) s :=
  (permanent_iff ..).trans (Fixed.correct p s)

theorem fixed :
    (∃m,run (row Fixed.source (Fixed.input p s))
      (date Fixed.source Fixed.source (Fixed.input p s) m 0)
      (site Fixed.source Fixed.source (Fixed.input p s) m 0)=true) ↔
        Halts (Two.step p) (Two.stopped p) s :=
  (detected_iff Fixed.source Fixed.source (Fixed.input p s)).trans (Fixed.correct p s)

theorem retry (service : Nat → Prop) (live : ∀i,∃m,i≤m ∧ service m)
    (rounds : Nat → Nat) (cut : Nat) :
    (∃m,cut≤m ∧ service m ∧
        alarm Fixed.source Fixed.source (Fixed.input p s) m (rounds m)=true) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (cofinal _ _ _ service live rounds cut).trans (Fixed.correct p s)

theorem layout :
    let e := literal Fixed.source
    e.left.bits=[false] ∧ e.right.bits=[false] ∧ e.data (Fixed.input p s)=
      [true,false]++Fixed.input p s++data Fixed.source++[true] :=
  TrackOrigin.compact _ _

end Rule30.Penta.Observer
