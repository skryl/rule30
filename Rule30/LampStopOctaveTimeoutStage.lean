import Rule30.LampStopOctaveTimeoutFetch

/-!
One reusable clock-to-clock instruction. It classifies an incoming
counter and data bit, applies conditional loads and NANDs, then returns
the actual accumulated charge and data to a fresh instance of exactly
the incoming signal interface. A fixed lower bound on the charge may
be subtracted from the nominal clock independently of the incoming data.
-/
namespace Rule30.LampStop.Octave.Timeout
open HiddenFollow.Phase hiding elapsed place distance
open Grid.Revisit.PhaseCounter
open Fork.Fetch hiding install west
open HiddenTile.Restart (under Past)
open Ruler (frame)

structure Count where
  excess : Nat
  bit : Bool
  deriving DecidableEq

def At (x : Row) (j : Int) (c : Count) := Signal x j 18 (34*c.excess) c.bit

structure Stage where
  positive : Bool
  jobs : List Job
  bias : Nat
  bound : ∀d,bias≤charge d jobs

namespace Stage

def phase (a : Stage) := 31+13*a.jobs.length
def duration (a : Stage) := 871+9180*records a.jobs+871*a.jobs.length+34*a.bias
def distance (a : Stage) := (1194:Int)+↑(space a.jobs)-↑a.duration
def latch (a : Stage) (c : Count) := decision a.positive c.excess c.bit

def collect (a : Stage) (d : Bool) : Count :=
  ⟨charge d a.jobs-a.bias,value d a.jobs⟩

def action (a : Stage) (c : Count) := a.collect (a.latch c)

def packet (a : Stage) (j : Int) (y : Row) :=
  under (Dock.tone a.phase) (j-a.distance) a.duration y

def tape (a : Stage) (j : Int) (y : Row) :=
  install a.positive j (place (a.packet j y) (j-1194) 31 a.jobs)

variable {x y : Row} {j : Int} {a : Stage} {d : Bool} {c : Count}

theorem header (h : ∀i,i<j → x i=a.tape j y i) :
    Chain x (j-1194) 31 a.jobs ∧
    ∀i,i<j-1194-↑(space a.jobs) → x i=a.packet j y i := by
  have w : ∀i,i<j-1194 → x i=place (a.packet j y) (j-1194) 31 a.jobs i := by
    intro i l
    rw [h _ (by omega),tape,install,if_pos l]
  refine ⟨(placed _ _ _ _).congr (fun i l => (w i l).symm),?_⟩
  intro i l
  rw [w i (by omega),untouched _ _ _ _ _ l]

theorem cost (a : Stage) (d : Bool) :
    871+elapsed d a.jobs=a.duration+34*(a.collect d).excess := by
  have := a.bound d
  unfold duration elapsed collect
  dsimp only
  omega

theorem close (h : ∀i,i<j → x i=a.tape j y i)
    (u : Signal x (j-1194) 31 871 d) :
    At (run x a.duration) (j-a.distance) (a.collect d) ∧
    ∀i,i<j-a.distance → run x a.duration i=y i := by
  obtain ⟨g,w⟩ := header h
  have z := g.arrive u
  rw [a.cost d] at z
  have f := align z
  have e : j-1194-↑(space a.jobs)=j-a.distance-↑a.duration := by unfold distance;omega
  rw [e] at z w
  rw [Signal,Nat.add_assoc] at z
  have k := Wheel.move z f
  rw [Int.sub_add_cancel] at k
  exact ⟨k,Dock.restore (p:=a.phase) w (fun r l => z.1 r (by omega))⟩

theorem step (h : ∀i,i<j → x i=a.tape j y i) (u : At x j c) :
    At (run x a.duration) (j-a.distance) (a.action c) ∧
    ∀i,i<j-a.distance → run x a.duration i=y i :=
  close h (issued h u)

theorem absent (h : ∀i,i<j → x i=a.tape j y i) (u : Idle x j 18 34) :
    At (run x a.duration) (j-a.distance) (a.collect a.positive) ∧
    ∀i,i<j-a.distance → run x a.duration i=y i := by
  have v := late (expose h) u
  apply close h
  cases t : a.positive <;> rw [t] at v <;> exact v

theorem background {i : Int} (h : Past y i) (l : i≤j-a.distance) :
    Past (a.tape j y) (i-4*↑a.duration) := by
  intro r e
  have b : r<j-1194-↑(space a.jobs) := by unfold distance at l;omega
  rw [(header (a:=a) (j:=j) (y:=y) (x:=a.tape j y) (fun _ _ => rfl)).2 _ b]
  exact h.underneath l (Dock.tone a.phase) a.duration _ e

end Stage
end Rule30.LampStop.Octave.Timeout
