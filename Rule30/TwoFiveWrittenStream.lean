import Rule30.TwoFiveWrittenPass

/-! The arithmetic packet always returns to the same sites.
One tape supports every initial packet and every subsequent
arithmetic choice. An ultimately periodic program admits an
ultimately periodic physical left tail. -/
namespace Rule30.Two.Feedback.Five.Written.Pass
open Routing.Op
open Rotor.Front.Pulse (eventuallyRepeats half_period)

abbrev Stream := Nat → Pass

def build (p : Stream) (i : Nat) : Nat → Row
  | 0 => fun _ => false
  | n+1 => (p i).make (build p (i+1) n)

def tape (p : Stream) (i : Nat) : Row := fun j => build p i (-j).toNat j

def input (p : Stream) (s : State) : Row := fun j =>
  if j<0 then tape p 0 j else if j<8 then (Five.packet s).testBit j.toNat else false

def time (p : Stream) : Nat → Nat
  | 0 => 0
  | i+1 => time p i+(p i).period

def state (p : Stream) (s : State) : Nat → State
  | 0 => s
  | i+1 => (p i).next (state p s i)

def Ready (p : Stream) (i : Nat) (x : Row) (s : State) := Held x (tape p i) s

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
  refine ⟨fun _ hi => if_pos hi,?_⟩
  intro j hi
  rw [input,if_neg (by omega),if_pos (by omega),Int.zero_add,show (j:Int).toNat=j by omega]

theorem exterior (p : Stream) (s r : State) (j : Int) (h : j<0 ∨ 8≤j) :
    input p s j=input p r j := by
  rcases h with e|e
  · rw [input,input,if_pos e,if_pos e]
  simp [input,show ¬j<8 by omega]

theorem Ready.prepared (h : Ready p i x s) :
    Held x ((p i).make (tape p (i+1))) s := ⟨h.1.trans (supply p i),h.2⟩

theorem Ready.step (h : Ready p i x s) :
    (p i).Trace x s ∧ Ready p (i+1) (run x (p i).period) ((p i).next s) :=
  send h.prepared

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
    (-(time p (i+k):Int)) (by omega)
  intro j hi
  let r := j+time p (i+k)
  have neg : r<0 := by unfold r;omega
  have a := (execute p s (i+k)).1.1 r neg
  have b := (execute p s i).1.1 r neg
  rw [repeated h] at a
  rw [Ruler.frame,Ruler.frame,
    show j+↑(time p (i+k)-time p i:Nat)+↑(time p i)=r by unfold r;omega]
  exact a.trans b.symm

end Rule30.Two.Feedback.Five.Written.Pass
