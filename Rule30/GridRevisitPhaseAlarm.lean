import Rule30.GridRevisitPhaseDock

/-!
Every mux conjunction admits the same spatial alarm observed
continuously. The receiver is identical for all programs of one
length. On a failed comparison the later pulse cannot cause a hit.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Mux.Alarm
open HiddenTile HiddenFollow.Phase
open Register (detector)

def time (n : Nat) := 8650*n
def phase (n : Nat) := 18+156*n
def port (n : Nat) := Dock.seam (time n)+11472*↑n
def background (n : Nat) : Row := fun i =>
  if i<Dock.seam (time n) then Dock.receiver (phase n) (time n) i else false
def row (ss : List Slot) := load (background ss.length) (port ss.length) (pairs ss)
def date (n : Nat) := Dock.date (time n)
def limit (n : Nat) := Restart.base (Turn.extent (Dock.size (time n)) 78)-4*↑(time n)

theorem location (ss : List Slot) :
    port ss.length-5736*↑(pairs ss).length=Dock.seam (time ss.length) := by
  rw [length];unfold port;omega

theorem west (ss : List Slot) (i : Int) (h : i<Dock.seam (time ss.length)) :
    row ss i=Dock.receiver (phase ss.length) (time ss.length) i := by
  rw [row,HiddenFollow.Phase.west _ _ _ _ (by rw [location];exact h),background,if_pos h]

theorem exterior (ss : List Slot) :
    Restart.Past (row ss) (limit ss.length) ∧
    ∀i,port ss.length+20≤i → row ss i=false := by
  constructor
  · intro i hi
    have q : i<Dock.seam (time ss.length) := by
      unfold limit Restart.base at hi
      unfold Dock.seam Dock.port Turn.origin Turn.port Buffer.center
      omega
    rw [west ss _ q]
    exact Dock.finite _ _ i hi
  intro i u
  rw [row,east _ _ _ _ u,background,if_neg (by unfold port at u;omega)]

theorem fires (ss : List Slot) (s : Nat) :
    detector.fires (run (row ss) s) ↔ s=date ss.length ∧ passed ss=true := by
  have b : Installed (row ss) (port ss.length) (pairs ss) := loaded _ _ _
  obtain ⟨t,e,g,z⟩ := b.product
  rw [location] at g z
  rw [length] at e
  rw [length,show 18+78*(2*ss.length)=phase ss.length by unfold phase;omega] at g
  have u := (total ss).1
  rw [Dock.detect (west ss) g z (by unfold time;omega) (by unfold time phase;omega),
      ←(total ss).2,decide_eq_true_eq,date]
  exact and_congr_right (fun _ => by unfold time;omega)

theorem signal (ss : List Slot) :
    detector.eventually (row ss) ↔ passed ss=true := by
  constructor
  · rintro ⟨t,h⟩;exact ((fires ss t).mp h).2
  exact fun h => ⟨_,(fires ss _).mpr ⟨rfl,h⟩⟩

theorem test (f : Bool → Bool → Bool) (u : List (Bool × Bool)) :
    detector.eventually (row (binary f u)) ↔ ∀z∈u,f z.1 z.2=true := by
  rw [signal,relation,List.all_eq_true]

theorem equality (u : List (Bool × Bool)) :
    detector.eventually (row (binary (· == ·) u)) ↔ ∀z∈u,z.1=z.2 := by
  rw [test];simp

theorem disjoint (u : List (Bool × Bool)) :
    detector.eventually (row (binary (fun a b => !(a && b)) u)) ↔
      ∀z∈u,z.1=true → z.2=false := by
  rw [test];simp

end Rule30.Grid.Revisit.PhaseCounter.Mux.Alarm
