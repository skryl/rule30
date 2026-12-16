import Rule30.MovingReelBloom

/-!
An eleven-tick gap emits one zero. A single launch emits all
thirteen bits of the program before the next symbol arrives.
-/
namespace Rule30.MovingReel.Bloom
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race hiding seed
open Rotor.Front.Pair.Compass.Queue.Flare (lit bit)
open Cancel.Feedback.Cascade (Low Mount load pull splice Stamp)
open Gauge (base wire rail Shield)
open Sand (Difference)
open Ballot (Marked)

def duration (b : Bool) := if b then 143 else 11
def push (b : Bool) (y : Row) := load (wire b) (duration b) y
def Clear (y : Row) := ∀j> (-127:Int),y j=base j
def Ready (z y : Row) := z=y ∨ Marked z y

variable {x y z : Row} {b : Bool} {k d : Nat} {j : Int}

theorem Clear.weak (a : Clear y) : Gauge.Clear y := fun _ h=>a _ (by omega)

theorem short : run (wire false) 11=base := by
  funext j
  rw [wire,if_neg (by decide),Gauge.phase,base,periodic]
  exact Rotor.Front.Pair.Compass.Queue.Flare.same (by omega)

theorem endWire (b : Bool) : Low (run (wire b) (duration b)) base := by
  cases b
  · rw [show duration false=11 from rfl,short];exact fun _ _=>rfl
  exact Gauge.returns true

theorem single (a : Clear y) (j : Int) (m : -127<j) :
    run (push b y) (duration b) j=run (wire b) (duration b) j := by
  rw [push,(pull _ _ _).1,splice]
  split
  · rw [a _ m,endWire b _ (by omega)]
  rfl

theorem protectedWire (a : Clear y) (l : k≤duration b)
    (w : -127-↑(duration b)+↑k<j) : run (push b y) k j=run (wire b) k j := by
  by_cases u : run (push b y) k=run (wire b) k
  · rw [u]
  obtain ⟨i,h⟩ := Difference.rightmost
    ((pull (wire b) (duration b) y).2 k l) u
  apply h.2
  apply Int.not_le.mp
  intro r
  have q := (h.move (duration b-k)).1
  rw [←run_add,←run_add,Nat.add_sub_of_le l] at q
  exact q (single a _ (by omega))

theorem clear (b : Bool) (a : Clear y) : Clear (push b y) := by
  intro j l
  have q := protectedWire (b:=b) a (k:=0) (by omega) (j:=j) (by omega)
  rw [run,run] at q
  rw [q]
  cases b
  · rfl
  rw [wire,if_pos rfl,Cancel.Feedback.Cascade.reference,Cancel.Feedback.behind 0 2
    (by change (-441:Int)+314<j;omega)]
  rfl

theorem Ready.install (f : Ready z (push b y)) :
    ∃x,Mount (wire b) y x z (duration b) := by
  rcases f with q|q
  · rw [q]
    refine ⟨wire b,fun _ _=>rfl,?_,fun _ _ _ _=>rfl⟩
    intro j l
    exact (pull (wire b) (duration b) y).2 0 (Nat.zero_le _) _ (by omega)
  refine ⟨rail z b,q.1,?_,fun _ l=>Gauge.aligned q.2
    (Nat.le_trans l (by cases b <;> decide)) b⟩
  intro j l
  cases b
  · rw [rail,if_neg (by decide),Cancel.Feedback.Cascade.mask,if_neg (by omega)]
  rw [rail,if_pos rfl,Cancel.Feedback.Cascade.model,if_neg (by omega)]

theorem Ready.read (f : Ready z (push b y)) (a : Clear y) (l : k<duration b) :
    run z k (-127)=run (wire b) k (-127) := by
  obtain ⟨x,m⟩ := f.install
  rw [m.below (Nat.le_of_lt l) _ (by decide)]
  exact protectedWire a (Nat.le_of_lt l) (by omega)

theorem Ready.dark (f : Ready z (push b y)) (l : k≤duration b) : ¬lit (run z k) := by
  obtain ⟨x,m⟩ := f.install
  have g := m.agree _ l
  rw [m.dark (by omega),lit,g _ (by decide),g _ (by decide),g _ (by decide),g _ (by decide)]
  exact Gauge.idle (Nat.le_trans l (by cases b <;> decide)) b

end Rule30.MovingReel.Bloom
