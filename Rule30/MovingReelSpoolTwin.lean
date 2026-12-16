import Rule30.MovingReelSpoolPass
import Rule30.DoubleRelayBobbinTrackExpansion

/-!
Every nonempty Twin configuration reached by the source has an
injective input row. Its even frames emit the entire next controller
word, followed by an end-of-pass symbol. Each pass is supplied with
its own input row.
-/
namespace Rule30.MovingReel.Spool
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track (Controller Alphabet Ready)
open DoubleRelay.Bobbin.Weave.Counter (Safe)
open Track.Twin (symbols compact controller compact_correct small)

variable {α : Type} (a : Alphabet α) (c : Controller α)
variable {w : List α} {r i n : Nat}

def supplied (w : List α) :=
  ∃k,let v := iterateSource (Track.step c) w k
     v≠[] ∧ accepts a (pass a c v)

theorem each (f : Safe c w) (s : Small c r)
    (l : iterateSource (Track.step c) w i≠[])
    (d : budget r (iterateSource (Track.step c) w i).length≤n) :
    let v := iterateSource (Track.step c) w i
    output a (pass a c v) n=(iterateSource (Track.step c) w (i+1)).map some++[none] :=
  by rw [Track.iter_next]; exact physical a c (f i l) s d

theorem simulation (g : w≠[]) (f : Safe c w) :
    supplied a c w ↔ Halts (Track.step c) (·=[]) w := by
  constructor
  · rintro ⟨k,l,h⟩
    exact ⟨k+1,by rw [Track.iter_next]; exact (empty a c (f k l)).mp h⟩
  rintro ⟨k,d⟩
  induction k with
  | zero => exact False.elim (g d)
  | succ k ih =>
    by_cases h : iterateSource (Track.step c) w k=[]
    · exact ih h
    rw [Track.iter_next] at d
    exact ⟨k,h,(empty a c (f k h)).mpr d⟩

variable {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m))

theorem twin (l : iterateSource (Track.step (controller p)) (compact s) i≠[])
    (d : 7*(iterateSource (Track.step (controller p)) (compact s) i).length+4≤n) :
    let v := iterateSource (Track.step (controller p)) (compact s) i
    output (symbols m) (pass (symbols m) (controller p) v) n=
      (iterateSource (Track.step (controller p)) (compact s) (i+1)).map some++[none] :=
  each _ _ (compact_correct p s).1 (r:=2) (small p) l d

theorem suppliedTwin :
    supplied (symbols m) (controller p) (compact s) ↔ Halts (Two.step p) (Two.stopped p) s :=
  (simulation _ _ (Track.Twin.present s) (compact_correct p s).1).trans
    (compact_correct p s).2

theorem fixed :
    supplied (symbols Universal.size) (controller Universal.program)
      (compact (Universal.initial p s)) ↔ Halts (Two.step p) (Two.stopped p) s :=
  (suppliedTwin Universal.program (Universal.initial p s)).trans (Universal.fixed p s)

end Rule30.MovingReel.Spool
