import Rule30.DoubleTapePentTable
import Rule30.DoubleTapePentSelect

/-!
An unlimited stream of arbitrary five-state loops. Every return
reuses the same physical station, independently of payload length.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent
open Routing.Op
set_option Elab.async false

abbrev Stream := Nat → Loop

theorem Loop.positive (p : Loop) : 0<p.period := by unfold period;omega

namespace Stream

def build (p : Stream) (i : Nat) : Nat → Row
  | 0 => fun _ => false
  | n+1 => (p i).make (build p (i+1) n)

def tape (p : Stream) (i : Nat) : Row := fun j => build p i (((-j).toNat+5835)/5836) j

def input (p : Stream) (s : State) : Row := fun j =>
  if j< -2 then tape p 0 (j+2) else Pent.select (seed 4) s j

def clock (p : Stream) : Nat → Nat
  | 0 => 0
  | i+1 => clock p i+(p i).period

def state (p : Stream) (s : State) : Nat → State
  | 0 => s
  | i+1 => (p i).next (state p s i)

def Ready (p : Stream) (i : Nat) (x : Row) (s : State) := Down x (tape p i) ∧ Mode x s

variable {p : Stream} {i k m n : Nat} {x : Row} {s : State}

theorem built (p : Stream) (i : Nat) (hn : k≤n) (hm : k≤m) :
    Pins (build p i n) (5836*k) (build p i m) := by
  induction k generalizing n m i with
  | zero => intro j lo hi;omega
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases m with
      | zero => omega
      | succ m =>
        rw [build,build]
        exact fun j lo hi => (p i).preserve (ih (i+1) (by omega : k≤n) (by omega : k≤m))
          j (by unfold Loop.period;omega) hi

theorem pins (p : Stream) (i n : Nat) : Pins (tape p i) (5836*n) (build p i n) :=
  fun j lo hi => built p i (Nat.le_refl (((-j).toNat+5835)/5836)) (by omega) j (by omega) hi

theorem supply (p : Stream) (i : Nat) :
    LeftEq (tape p i) ((p i).make (tape p (i+1))) := by
  intro j hi
  let k := ((-j).toNat+5835)/5836
  have e := pins p i (k+1) j (by unfold k;omega) hi
  rw [build] at e
  exact e.trans ((p i).preserve (pins p (i+1) k) j (by unfold k;omega) hi).symm

theorem start (p : Stream) (s : State) : Ready p 0 (input p s) s := by
  refine ⟨?_,((seed_ready 4).select s).copy (fun _ _ => if_neg (by omega))⟩
  intro i hi
  rw [shift,input,if_pos (by omega),show i+ -2+2=i by omega]

theorem exterior (p : Stream) (s r : State) (j : Int)
    (a : j≠ -2) (b : j≠7) (c : j≠9) (d : j≠18) (e : j≠19) (f : j≠27) (g : j≠31) : input p s j=input p r j := by
  simp [input,Pent.select,change,a,b,c,d,e,f,g]

theorem blank (p : Stream) (s : State) (j : Int) (hi : 44≤j) : input p s j=false := by
  rw [input,if_neg (by omega),Pent.blank _ _ hi]

theorem Ready.prepared (h : Ready p i x s) :
    Down x ((p i).make (tape p (i+1))) := LeftEq.trans h.1 (supply p i)

theorem Ready.step (h : Ready p i x s) :
    (p i).Trace x s ∧ Ready p (i+1) (run x (p i).period) ((p i).next s) :=
  Loop.send (p:=p i) h.prepared h.2

theorem execute (p : Stream) (s : State) (i : Nat) :
    let x := run (input p s) (clock p i)
    Ready p i x (state p s i) ∧ (p i).Trace x (state p s i) := by
  have live (j : Nat) : Ready p j (run (input p s) (clock p j)) (state p s j) := by
    induction j with
    | zero => simpa [clock,state,run] using start p s
    | succ j ih =>
      rw [clock,Rule30.run_add,state]
      exact ih.step.2
  exact ⟨live i,(live i).step.1⟩

theorem single (p : Stream) (j : Int) : input p 0 j≠input p 4 j ↔ j= -2 := by
  rw [input,input]
  split
  · simp;omega
  exact Pent.single _ _

theorem read (p : Stream) (s : State) (i : Nat) :
    Pent.read (run (input p s) (clock p i))=state p s i := (execute p s i).1.2.readout

theorem repeated (h : ∀ j, i≤j → p (j+k)=p j) : tape p (i+k)=tape p i := by
  have eq (j : Nat) (hj : i≤j) (n : Nat) : build p (j+k) n=build p j n := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih =>
      rw [build,build,h _ hj,show j+k+1=j+1+k by omega,ih (j+1) (by omega)]
  funext j
  exact congrFun (eq i (Nat.le_refl _) _) j

theorem later (p : Stream) (i k : Nat) : clock p i+k≤clock p (i+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [←Nat.add_assoc i k 1,clock]
    have := (p (i+k)).positive
    omega

end Stream
end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent
