import Rule30.TrackStationPrefix

namespace Rule30.TrackStation
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle
open TrackRay (Ray depth tip)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open Weave.Counter (Program)

variable {B C : Board} {P : CTS.Program} {s n : Nat} {q : State P}

theorem Notice.transfer (v : Notice B s q n) (h : History B C n) :
    s≤n ∧ Notice C s q n := by
  induction v with
  | now e => exact ⟨Nat.le_refl _,.now e⟩
  | next w _ ih =>
    obtain ⟨l,z⟩ := ih h
    obtain ⟨x,y,a,b,d,g,j⟩ := w
    obtain ⟨e,f⟩ := j.transfer (h.cut l)
    have := g.order
    exact ⟨by omega,.next ⟨x,y,a,b,d,g.replace (h.cut (by omega)),f⟩ z⟩

/-- The report depends only on the initial station flags and on the
first interruptions already available through the logical report tick. -/
theorem causal (v : Reports B P n) (h : History B C n) : Reports C P n :=
  (Notice.transfer v h).2

variable {m : Nat} (p : Program (Fin m)) (s : Two.Config (Fin m))

def input := place (Twin.Fixed.seed p s)

theorem fixed :
    (∃n,Reports (input p s) Twin.Fixed.program n) ↔
    Halts (Two.step p) (Two.stopped p) s :=
  (iff_halts (nonempty p s) _).trans (Twin.Fixed.correct p s)

theorem quiet (g : ¬Halts (Two.step p) (Two.stopped p) s) (n : Nat) :
    ¬Reports (input p s) Twin.Fixed.program n :=
  fun e => g ((fixed p s).mp ⟨n,e⟩)

theorem reports (g : Halts (Two.step p) (Two.stopped p) s) :
    ∃n,∀t,Reports (input p s) Twin.Fixed.program t ↔ t=n := by
  obtain ⟨n,v⟩ := (fixed p s).mpr g
  exact ⟨n,fun t => ⟨fun w => Notice.unique w v,by rintro rfl;exact v⟩⟩

theorem generatedHeads (k : Nat) (l : (Twin.Fixed.seed p s).length≤k)
    {b : Bool} {v : Word} (e : TrackRay.command Twin.Fixed.program (Twin.Fixed.seed p s) k=b::v) :
    let B := input p s
    ∃t d,k≤t ∧ ¬B.initial d ∧ (∃r,r+d/2<t ∧ EndAt B r d ∧ Fresh B r) ∧
      Next B (t+2^(3*k)) (depth (3*k)) d ∧ Pass B d (t+2^(3*k)) ∧
      bit B (t+2^(3*k)) d=b ∧ t+2^(3*k)+d/2≤t+3*2^(3*k) := by
  obtain ⟨t,y,z,_⟩ := TrackRay.all e
  obtain ⟨d,w⟩ := generated (nonempty p s) l z
  exact ⟨t,d,y,w⟩

end Rule30.TrackStation
