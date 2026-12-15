import Rule30.ForwardLoomBendWheelTurn

/-! A new admission at every turn. The station and the single
incoming cell always have the same absolute coordinates. Changing
one arriving bit preserves the older item and every future command. -/
namespace Rule30.ForwardLoom.Bend.Wheel
open HiddenTile
open HiddenTile.Willow (Slot pair encode older newer)
open HiddenTile.Twig (Feed state)
open HiddenTile.Cascade (set)
open HiddenTile.Ivy (machine)
open Two.Feedback.Five (Held)

def build (f : Feed) (n : Nat) : Nat → Row
  | 0 => fun _ => false
  | k+1 => tape (f n) (build f (n+1) k)

theorem stable (f : Feed) (n u v : Nat) (j : Int)
    (l : j<0) (a : -j≤206750*↑u) (b : -j≤206750*↑v) :
    build f n u j=build f n v j := by
  induction u generalizing n v j with
  | zero => omega
  | succ u ih =>
    cases v with
    | zero => omega
    | succ v =>
      rw [build,build]
      exact tapeSame _ l (fun _ _ q => ih _ _ _ q (by omega) (by omega))

def supply (f : Feed) (n : Nat) : Row := fun j =>
  if j<0 then build f n ((-j).toNat/period+1) j else false

def Ready (x : Row) (f : Feed) (n : Nat) (i : Slot) := Held (machine x) (supply f n) (encode i)
def atTurn (x : Row) (k : Nat) := run x (period*k)
def arrive (x : Row) (k : Nat) := run x (period*k+intake)
def write (x : Row) (k : Nat) (v : Bool) := set (arrive x k) 16868 (!v)

theorem installed (f : Feed) (n : Nat) :
    Routing.Op.LeftEq (supply f n) (tape (f n) (supply f (n+1))) := by
  intro i hi
  rw [supply,if_pos hi,build]
  apply tapeSame _ hi
  intro k l q
  rw [supply,if_pos q]
  unfold period
  exact stable _ _ _ _ _ q (by omega) (by omega)

variable {x : Row} {i : Slot} {f : Feed} {n p : Nat}

theorem Ready.turn (g : Ready x f n i) :
    Turn (machine x) i (f n) (supply f (n+1)) :=
  ⟨g.base.trans (installed f n),g.data⟩

theorem machine_run (x : Row) (t : Nat) : machine (run x t)=run (machine x) t :=
  (Fir.view_run _ _ _).symm

theorem Ready.next (g : Ready x f n i) : Ready (run x period) f (n+1) (f n i) := by
  rw [Ready,machine_run]
  exact g.turn.finish

theorem Ready.after (g : Ready x f n i) (k : Nat) :
    Ready (atTurn x k) f (n+k) (state f n i k) := by
  induction k with
  | zero => exact g
  | succ k ih =>
    rw [atTurn,Nat.mul_succ,run_add,state]
    exact ih.next

theorem Ready.stored (g : Ready x f n i) (k : Nat) :
    atTurn x k 16860=older (state f n i k) ∧
    atTurn x k 16863=newer (state f n i k) :=
  Willow.cells (g.after k)

theorem Ready.admit (g : Ready x f n i) (k : Nat) :
    Admission (machine (arrive x k)) (state f n i (k+1)) (supply f (n+k+1)) := by
  rw [arrive,run_add,machine_run,state]
  exact (g.after k).turn.admit

theorem Admission.center {y : Row} (h : Admission (machine x) i y) :
    x 16863=older i ∧ x 16868=(!newer i) := h.values

theorem Ready.received (g : Ready x f n i) (k : Nat) :
    arrive x k 16863=older (state f n i (k+1)) ∧
    arrive x k 16868=(!newer (state f n i (k+1))) :=
  (g.admit k).center

theorem Ready.write (g : Ready x f n i) (k : Nat) (v : Bool) :
    Ready (run (Wheel.write x k v) 11) f (n+k+1) (pair (older (state f n i (k+1))) v) := by
  have e : machine (Wheel.write x k v)=set (machine (arrive x k)) 12 (!v) := by
    funext j
    rw [machine,Wheel.write,Fir.view,Cascade.set,Cascade.set,machine,Fir.view]
    simp only [show (16856:Int)+j=16868 ↔ j=12 by omega]
  rw [Ready,machine_run,e]
  exact (g.admit k).1.changed v

theorem common (r : Ivy.Repeats f n p) : supply f (n+p)=supply f n := by
  have g (k a : Nat) (l : n≤a) : build f (a+p) k=build f a k := by
    induction k generalizing a with
    | zero => rfl
    | succ k ih =>
      rw [build,build,r.2 a l,show a+p+1=a+1+p by omega,ih _ (by omega)]
  funext j
  rw [supply,supply,g _ n (by omega)]

end Rule30.ForwardLoom.Bend.Wheel
