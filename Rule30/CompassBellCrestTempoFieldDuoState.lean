import Rule30.CompassBellCrestTempoFieldDuo

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Duo
open Rule30.HiddenTile
open Rule30.HiddenTile.Difference.Pivot.Tempo.Field
open Rule30.HiddenTile.Difference.Pivot.Five.Stock (flip)

def width (k : Nat) := 7*k+2
def body (v : Nat) := 2^9*v+packet
def advance (v : Nat) := Pace.roll (body v) 8
def series : Nat → Nat → Nat
  | 0,v => v
  | t+1,v => series t (advance v)

def State (x : Row) (k v : Nat) := Shell x k ∧ Strip x (place k) (width k) v

variable {x : Row} {j : Int} {k v t : Nat}

theorem rolled (r : Strip x j k v) (t : Nat) :
    Strip (run x t) (j+↑t) (k-2*t) (Pace.roll v t) := by
  have g (u : Nat) : Strip (Ruler.frame x u) j (k-2*u) (Pace.roll v u) := by
    induction u with
    | zero => rw [Ruler.origin];exact r
    | succ u ih =>
      rw [show k-2*(u+1)=k-2*u-2 by omega]
      exact ih.next
  intro i hi
  have a := g t i hi
  rwa [Ruler.frame,show j+↑i+↑t=j+↑t+↑i by omega] at a

theorem State.packet (s : State x (k+1) v) :
    Strip x (place (k+1)-9) (9+width (k+1)) (body v) :=
  Pace.join (l:=9) s.1.ready.last s.2 (by decide)

theorem State.next (s : State x (k+1) v) :
    State (run x 8) k (advance v) := by
  have a := rolled s.packet 8
  rw [show place (k+1)-9+↑(8:Nat)=place k by unfold place;omega,
    show 9+width (k+1)-2*8=width k by unfold width;omega] at a
  exact ⟨s.1.next,a⟩

theorem State.after (d : Nat) (s : State x (d+k) v) :
    State (run x (8*d)) k (series d v) := by
  induction d generalizing x v with
  | zero =>
    rw [Nat.zero_add] at s
    exact s
  | succ d ih =>
    rw [show d+1+k=d+k+1 by omega] at s
    rw [show 8*(d+1)=8+8*d by omega,run_add,series]
    exact ih s.next

theorem State.alter (s : State x k v) (i : Nat) :
    State (flip x (place k+↑i)) k (v ^^^ 2^i) :=
  ⟨s.1.alter (by omega),Tap.change s.2 i⟩

theorem State.low (s : State x k v) : x (place k)=v.testBit 0 := by
  simpa only [Int.natCast_zero,Int.add_zero] using s.2 0 (by unfold width;omega)

theorem State.control (s : State x k v) : x (place k+1)=v.testBit 1 :=
  s.2 1 (by unfold width;omega)

theorem State.finish (s : State x 0 v) (l : v.testBit 0=false) :
    Key.Open x station true ∧ x lastBit=v.testBit 1 := by
  have f := s.low
  have g := s.control
  rw [place,Int.natCast_zero,Int.add_zero,l] at f
  rw [place,Int.natCast_zero,Int.add_zero,Int.sub_add_cancel] at g
  exact ⟨s.1.opens f,g⟩

theorem reports (s : State (run x t) 0 v) (l : v.testBit 0=false) (m : t≤160) :
    rings x ↔ v.testBit 1=true := by
  obtain ⟨u,b⟩ := s.finish l
  rw [Key.exact (beginsAt u m) u,←show lastBit=Key.tap station from rfl,b]

theorem State.pulse (s : State x (k+1) v) (l : v%128%16≠8) :
    let j := place (k+1)
    run x 7 (j-1)=(!(advance v).testBit 1) ∧
      Rule30.step (flip (run x 7) (j-1))=flip (run x 8) (place k+1) := by
  have w : Tap.Ready x (place (k+1)) (v%128) :=
    ⟨s.1.ready.last,s.2.trim (by unfold width;omega) rfl⟩
  obtain ⟨u,b⟩ := w.flanks (Nat.mod_lt _ (by decide)) l
  dsimp only
  rw [show place k+1=place (k+1) by unfold place;omega]
  refine ⟨?_,isolated u b⟩
  have g := s.next.control
  rw [show place k+1=place (k+1) by unfold place;omega] at g
  rw [←g,show run x 8=Rule30.step (run x 7) by rfl,Rule30.step,b,localRule]
  simp

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Duo
