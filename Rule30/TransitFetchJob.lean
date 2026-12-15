import Rule30.TransitFetchScan
import Rule30.TransitFetchIssue

/-!
Each job scans an array of tests and then executes the selected
instruction stream. Time and address formulas apply directly to
the launch row and any east continuation.
-/
namespace Rule30.Transit.Fetch
open Ruler (frame)

structure Job where
  tests : Nat
  size : Nat
  plan : Tests
  low : Script
  high : Script

namespace Job
variable (r : Job)

def length := 4*r.tests+2*(delay*r.size+5)
def bits (j : Nat) :=
  if j<4*r.tests then scan r.plan j
  else prep (lead (stream r.low r.high)) (j-4*r.tests)

def flag (b : Bool) := flags r.plan b r.tests
def action (b : Bool) := select r.low r.high (r.flag b)
def tick (i : Nat) := 2*r.tests+issue i
def ray (i : Nat) := place i-2*↑(2*r.tests)

def Runs (x : Row) :=
  (∀ j, j<r.tests → (r.plan j).Trace (launch x (2*j)) ∧
    launch x (2*j) (-2)=flags r.plan (x (-2)) j) ∧
  launch x (2*r.tests) (-2)=r.flag (x (-2)) ∧
  ∀ i, i<r.size → Executes (launch x (2*r.tests)) i (r.action (x (-2)) i)

variable {x : Row} {j k i : Nat}

theorem within (a : i<r.size) :
    2*(r.tick i+2)≤r.length := by
  unfold tick issue length delay
  omega

theorem first (l : j<4*r.tests) : r.bits j=scan r.plan j := by
  rw [bits,if_pos l]

theorem tail (h : Ready x r.bits k) (b : r.length≤k) :
    Ready (launch x (2*r.tests)) (prep (lead (stream r.low r.high)))
      (2*(delay*r.size+5)) := by
  apply h.split (by unfold length at b;omega)
  intro j _
  rw [bits,if_neg (by omega),show 2*(2*r.tests)+j-4*r.tests=j by omega]

theorem run (h : Ready x r.bits k) (b : r.length≤k) : r.Runs x := by
  have l : 4*r.tests≤k := by unfold length at b;omega
  have u := (fun i g => r.first (j:=i) g)
  have f := result h u l (Nat.le_refl _)
  refine ⟨fun _ g => ⟨stage h u l g,result h u l (Nat.le_of_lt g)⟩,f,?_⟩
  intro i g
  have e := execute (i:=i) (r.tail h b) (by unfold issue delay;omega)
  rw [f] at e
  exact e

theorem gate (h : r.Runs x) (g : i<r.size) :
    Port (frame x (r.tick i)) (r.ray i) (r.action (x (-2)) i) ∧
    Fired (frame x (r.tick i)) (r.ray i) (r.action (x (-2)) i) := by
  have e := (h.2.2 i g).1
  rw [Port] at e
  simp only [later] at e
  have u : Port (frame x (r.tick i)) (r.ray i) (r.action (x (-2)) i) := by
    unfold Port tick ray
    have v (a b c : Int) : a-b+c=a+c-b := by omega
    simp only [v]
    exact e
  exact ⟨u,applyGate u⟩

end Job
end Rule30.Transit.Fetch
