import Rule30.WatchHeadCanalSlot

/-! The selected bit is the actual highest changed Queue tap.
The moving reader has the literal encoded table at every strobe. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Latch.Slot
open Compass.Pulse (Word)
open Ruler (frame)
open HeadContact (Train)

variable (s : Slot)

def clock (w : Word) : Fast.Clock where
  x := s.row w
  d := s.root
  P := (train s.z).period
  E := launch 0 w
  B := fun j => witness (site s.n) s.root ((train s.z).period*2^j)
  H := by
    intro i hi
    have a := s.intact w 1 i hi
    rwa [Nat.mul_one,←s.intactZero w i hi] at a
  L := by
    intro j
    rw [power,←Nat.pow_add]
    exact (s.back w).changed s.root _

theorem header (w : Word) : (s.clock w).table s.z.length (s.row w)=s.z := by
  apply List.ext_getElem
  · simp [Fast.Clock.table]
  intro i hi hj
  simp only [Fast.Clock.table,List.getElem_ofFn]
  rw [show (s.clock w).d=s.root by rfl,show (s.clock w).P=(train s.z).period by rfl,
    Ruler.same (s.intactZero w) _ _ (by omega),frame,move,translate,
    show s.root+1+↑i+↑((train s.z).period-1:Nat)-s.root=
      ↑i+1+↑((train s.z).period-1:Nat) by omega,
    ←frame, retrieve _ _ (by omega),form,HeadSplit.header,if_neg (by omega),
    if_pos (by omega),show (↑i+1-(1:Int)).toNat=i by omega,
    Watched.pack_bit,List.getElem?_eq_getElem hj]
  rfl

theorem enabled (p : CTS.Program) (e : s.z=Queue.data p) (w : Word) :
    (s.clock w).Enabled p := by
  rw [Fast.Clock.Enabled,←e]
  exact s.header w

private theorem displacement (e : Train) (k a : Nat) :
    Rightmost (e.phase (a+2^k)) (e.phase a) (e.ray k) := by
  have f : Rightmost (e.phase (2^k)) (e.phase 0) (e.ray k) := by
    rw [e.zero,←Nat.mul_one (2^k)]
    constructor
    · rw [e.value,e.start.2 _ (by unfold Train.ray;have := (e.bounds k).1;omega)]
      decide
    intro i hi
    by_cases u : i<e.site
    · rw [e.clear k 1 i hi u,e.start.2 _ u]
    exact e.reset _ _ (by omega)
  have g := Ruler.front f (e.period*a)
  rwa [←e.phase_add,←e.phase_add,Nat.zero_add,Nat.add_comm _ a] at g

theorem changed (w : Word) :
    Rightmost ((s.clock w).row (2^(s.j+1))) (s.row w) s.pin := by
  have a := displacement (train s.z) (s.j+1) (age s.j w)
  have q := s.high w 0
  rw [Nat.mul_zero,Ruler.origin,Nat.add_zero] at q
  change Rightmost (frame (s.row w) ((train s.z).period*2^(s.j+1))) (s.row w) s.pin
  constructor
  · rw [s.high _ _ _ (Int.le_refl _),q _ (Int.le_refl _),
      show s.pin-s.root=(train s.z).ray (s.j+1) by unfold root;omega]
    exact a.1
  intro i hi
  rw [s.high _ _ _ (by omega),q _ (by omega)]
  exact a.2 _ (by unfold root;omega)

theorem focus (w : Word) : (s.clock w).tap (s.j+1)=s.pin := by
  have x := (s.clock w).change (s.j+1)
  have y := s.changed w
  rcases Int.lt_trichotomy ((s.clock w).tap (s.j+1)) s.pin with h|h|h
  · exact False.elim (y.1 (x.2 _ h))
  · exact h
  exact False.elim (x.1 (y.2 _ h))

theorem sender {w v : Word} {a : Bool} (h : launch 0 w+s.u=launch s.j (a::v)) :
    (s.clock w).row s.u ((s.clock w).tap (s.j+1))=a ∧
    run (s.row w) s.time (s.base+31)=a := by
  have q := s.high w s.u s.pin (Int.le_refl _)
  rw [show s.pin-s.root=(train s.z).ray (s.j+1) by unfold root;omega,tapRead _ h] at q
  refine ⟨by rw [s.focus];exact q,?_⟩
  rw [frame,show (train s.z).period*s.u=s.time from rfl,
    show s.pin+↑s.time=s.base+31 by unfold pin;omega] at q
  exact q

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Latch.Slot
