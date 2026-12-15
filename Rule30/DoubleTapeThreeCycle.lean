import Rule30.DoubleTapeThreeDebit
import Rule30.DoubleTapeThreeLoop

/-!
Ordinary permutation and merger cards interleave with stationary
arithmetic returns. Both directions use exactly the same trit sites.
One initial tape serves all three starting states and all later
arithmetic outcomes. Ultimately periodic instructions admit an
ultimately periodic left exterior.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three
open Routing.Op
open Rotor.Front.Pulse (eventuallyRepeats half_period)
set_option Elab.async false

inductive Op where
  | key : Key → Op
  | debit : Debit → Op
  | loop : Three.Loop → Op

namespace Op

def period : Op → Nat
  | .key _ => 404
  | .debit p => p.period
  | .loop p => p.period

def next : Op → State → State
  | .key k => Three.next k
  | .debit p => p.next
  | .loop p => p.next

def make : Op → Row → Row
  | .key k => Three.make k
  | .debit p => p.make
  | .loop p => p.make

def Trace (o : Op) (x : Row) (q : State) : Prop :=
  match o with
  | .key k => Drive x k ∧ Mode x q ∧ Three.read (run x 404)=Three.next k q
  | .debit p => p.Trace x q
  | .loop p => p.Trace x q

theorem pos (o : Op) : 0<o.period := by
  cases o with
  | key => rw [period];decide
  | debit => rw [period,Debit.period];omega
  | loop => rw [period,Three.Loop.period];omega

theorem preserve (o : Op) {x y : Row} {n : Nat} (a : Pins x n y) :
    Pins (o.make x) (o.period+n) (o.make y) := by
  cases o with
  | key k => exact Three.make.pins k a
  | debit p => exact p.preserve a
  | loop p => exact p.preserve a

theorem send {x y : Row} {o : Op} {q : State} (l : Down x (o.make y)) (h : Mode x q) :
    o.Trace x q ∧ Down (run x o.period) y ∧ Mode (run x o.period) (o.next q) := by
  cases o with
  | key k =>
    change Down x (Three.make k y) at l
    exact ⟨⟨l.drive,h,(l.drive.next h).readout⟩,l.send h⟩
  | debit p => exact Debit.send (p:=p) l h
  | loop p => exact Three.Loop.send (p:=p) l h

end Op
namespace Cycle

abbrev Stream := Nat → Op

def build (p : Stream) (i : Nat) : Nat → Row
  | 0 => fun _ => false
  | n+1 => (p i).make (build p (i+1) n)

def tape (p : Stream) (i : Nat) : Row := fun j => build p i (-j).toNat j

def input (p : Stream) (s : State) : Row := fun j =>
  if j< -2 then tape p 0 (j+2) else Three.select (seed 2) s j

def time (p : Stream) : Nat → Nat
  | 0 => 0
  | i+1 => time p i+(p i).period

def state (p : Stream) (s : State) : Nat → State
  | 0 => s
  | i+1 => (p i).next (state p s i)

def Ready (p : Stream) (i : Nat) (x : Row) (s : State) := Down x (tape p i) ∧ Mode x s

variable {p : Stream} {i k m n : Nat} {x : Row} {s : State}

theorem built (p : Stream) (i : Nat) (hn : k≤n) (hm : k≤m) :
    Pins (build p i n) k (build p i m) := by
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
          j (by have := (p i).pos;omega) hi

theorem pins (p : Stream) (i n : Nat) : Pins (tape p i) n (build p i n) :=
  fun j lo hi => built p i (Nat.le_refl (-j).toNat) (by omega) j (by omega) hi

theorem supply (p : Stream) (i : Nat) :
    LeftEq (tape p i) ((p i).make (tape p (i+1))) := by
  intro j hi
  let k := (-j).toNat
  have e := pins p i (k+1) j (by unfold k;omega) hi
  rw [build] at e
  exact e.trans ((p i).preserve (pins p (i+1) k) j (by unfold k;omega) hi).symm


theorem start (p : Stream) (s : State) : Ready p 0 (input p s) s := by
  refine ⟨?_,((seed_ready 2).select s).copy (fun _ _ => if_neg (by omega))⟩
  intro i hi
  rw [shift,input,if_pos (by omega),show i+ -2+2=i by omega]

theorem exterior (p : Stream) (s r : State) (j : Int)
    (a : j≠ -2) (b : j≠7) (c : j≠9) : input p s j=input p r j := by
  simp [input,Three.select,a,b,c]

theorem blank (p : Stream) (s : State) (j : Int) (hi : 22≤j) : input p s j=false := by
  rw [input,if_neg (by omega),Three.select,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  exact seed_blank _ _ hi

theorem Ready.prepared (h : Ready p i x s) :
    Down x ((p i).make (tape p (i+1))) := LeftEq.trans h.1 (supply p i)

theorem Ready.step (h : Ready p i x s) :
    (p i).Trace x s ∧ Ready p (i+1) (run x (p i).period) ((p i).next s) :=
  Op.send (o:=p i) h.prepared h.2

theorem execute (p : Stream) (s : State) (i : Nat) :
    let x := run (input p s) (time p i)
    Ready p i x (state p s i) ∧ (p i).Trace x (state p s i) := by
  have live (j : Nat) : Ready p j (run (input p s) (time p j)) (state p s j) := by
    induction j with
    | zero => simpa [time,state,run] using start p s
    | succ j ih =>
      rw [time,Rule30.run_add,state]
      exact ih.step.2
  exact ⟨live i,(live i).step.1⟩

theorem repeated (h : ∀ j, i≤j → p (j+k)=p j) : tape p (i+k)=tape p i := by
  have eq (j : Nat) (hj : i≤j) (n : Nat) : build p (j+k) n=build p j n := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih =>
      rw [build,build,h _ hj,show j+k+1=j+1+k by omega,ih (j+1) (by omega)]
  funext j
  exact congrFun (eq i (Nat.le_refl _) _) j

theorem later (p : Stream) (i k : Nat) : time p i+k≤time p (i+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [←Nat.add_assoc i k 1,time]
    have := (p (i+k)).pos
    omega

theorem periodic (p : Stream) (s : State) (i k : Nat) (pos : 0<k)
    (h : ∀ j, i≤j → p (j+k)=p j) : eventuallyRepeats (input p s) := by
  have l := later p i k
  apply half_period (time p (i+k)) (time p i) (time p (i+k)-time p i)
    (-2-(time p (i+k):Int)) (by omega)
  intro j hi
  let r := j+time p (i+k)+2
  have neg : r<0 := by unfold r;omega
  have a := (execute p s (i+k)).1.1 r neg
  have b := (execute p s i).1.1 r neg
  rw [repeated h,shift] at a
  rw [shift] at b
  rw [Ruler.frame,Ruler.frame,
    show j+↑(time p (i+k)-time p i:Nat)+↑(time p i)=r+ -2 by unfold r;omega,
    show j+↑(time p (i+k):Nat)=r+ -2 by unfold r;omega]
  exact a.trans b.symm


theorem read (p : Stream) (s : State) (i : Nat) :
    Three.read (run (input p s) (time p i))=state p s i :=
  (execute p s i).1.2.readout

theorem arithmetic {u : Debit} (e : p i=.debit u) (s : State) :
    let x := run (input p s) (time p i)
    u.Trace x (state p s i) ∧
    Three.read (run (input p s) (time p (i+1)))=u.dispatch (u.number.state (u.choose (Three.read x))) := by
  have f := (execute p s i).2
  rw [e] at f
  dsimp only
  rw [read,read,state,e]
  exact ⟨f,rfl⟩

end Cycle
end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three
