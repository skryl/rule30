import Rule30.Simulation

/-! A source language of finite-state FIFO sweeps. Remove each original
bit exactly once, enqueuing its output on the right. A final suffix
follows the last original bit. The internal memory resets each sweep.
Composition has additive register width and needs no second work tape. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 680

abbrev Word := List Bool

structure Small (Q : Type) where
  width : Nat
  encode : Q → Fin width → Bool
  unique : ∀{x y},encode x=encode y → x=y

def bit : Small Bool := ⟨1,fun b _ => b,fun {_ _} h => congrFun h ⟨0,by decide⟩⟩
def unit : Small Unit := ⟨0,fun _ _ => false,fun {_ _} _ => rfl⟩
def phase (n : Nat) : Small (Fin n) where
  width := n
  encode := fun a i => decide (a=i)
  unique := by
    intro x y e
    have a := congrFun e x
    exact ((decide_eq_true_eq).mp (a.symm.trans (decide_eq_true rfl))).symm

def saved : Small (Option Bool) where
  width := 2
  encode := fun x i => if i.val=0 then x.isSome else x.getD false
  unique := by
    intro x y h
    have r := congrFun h ⟨0,by decide⟩
    have q := congrFun h ⟨1,by decide⟩
    rcases x with _|(_|_) <;> rcases y with _|(_|_) <;> first | rfl | contradiction

def Small.pair {Q R : Type} (m : Small Q) (n : Small R) : Small (Q × R) where
  width := m.width+n.width
  encode := fun q i => if h : i.val<m.width then m.encode q.1 ⟨i.val,h⟩
    else n.encode q.2 ⟨i.val-m.width,by omega⟩
  unique := by
    intro x y e
    apply Prod.ext
    · apply m.unique
      funext i
      have a := congrFun e ⟨i.val,by omega⟩
      simpa only [dif_pos i.isLt] using a
    apply n.unique
    funext i
    have a := congrFun e ⟨m.width+i.val,by omega⟩
    simp only [dif_neg (by omega : ¬m.width+i.val<m.width),Nat.add_sub_cancel_left] at a
    exact a

structure Machine where
  Q : Type
  memory : Small Q
  start : Q
  pull : Q → Bool → Q
  send : Q → Bool → Word
  flush : Q → Word

namespace Machine
variable (m : Machine)

def endState : m.Q → Word → m.Q
  | q,[] => q
  | q,a::v => endState (m.pull q a) v

def sendAll : m.Q → Word → Word
  | _,[] => []
  | q,a::v => m.send q a ++ sendAll (m.pull q a) v

def sweep (q : m.Q) (v : Word) := m.sendAll q v ++ m.flush (m.endState q v)
def step (v : Word) := m.sweep m.start v

theorem finish (q : m.Q) : m.sweep q []=m.flush q := rfl
theorem read (q : m.Q) (a : Bool) (v : Word) :
    m.sweep q (a::v)=m.send q a++m.sweep (m.pull q a) v := by
  rw [sweep,sendAll,endState,sweep,List.append_assoc]

theorem endAppend (q : m.Q) (u v : Word) :
    m.endState q (u++v)=m.endState (m.endState q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih => exact ih _

theorem sendAppend (q : m.Q) (u v : Word) :
    m.sendAll q (u++v)=m.sendAll q u++m.sendAll (m.endState q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih =>
    rw [List.cons_append,sendAll,sendAll,endState,ih,List.append_assoc]

theorem sweepAppend (q : m.Q) (u v : Word) :
    m.sweep q (u++v)=m.sendAll q u++m.sweep (m.endState q u) v := by
  rw [sweep,endAppend,sendAppend,List.append_assoc,sweep]

def thenDo (r : Machine) : Machine where
  Q := m.Q × r.Q
  memory := m.memory.pair r.memory
  start := (m.start,r.start)
  pull q b := (m.pull q.1 b,r.endState q.2 (m.send q.1 b))
  send q b := r.sendAll q.2 (m.send q.1 b)
  flush q := r.sweep q.2 (m.flush q.1)

theorem pipe (r : Machine) (p : m.Q) (q : r.Q) (v : Word) :
    (m.thenDo r).sweep (p,q) v=r.sweep q (m.sweep p v) := by
  induction v generalizing p q with
  | nil => rfl
  | cons a v ih =>
    rw [read,m.read,r.sweepAppend]
    exact congrArg (List.append (r.sendAll q (m.send p a))) (ih _ _)

theorem composed (r : Machine) (v : Word) :
    (m.thenDo r).step v=r.step (m.step v) := m.pipe r _ _ _

def identity : Machine where
  Q := Unit
  memory := unit
  start := ()
  pull q _ := q
  send _ b := [b]
  flush _ := []

theorem same (v : Word) : identity.step v=v := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    rw [step,read]
    exact congrArg (List.cons a) ih

end Machine

def chain : List Machine → Machine
  | [] => Machine.identity
  | m::ms => m.thenDo (chain ms)

theorem linked (v : Word) (m : Machine) (ms : List Machine) :
    (chain (m::ms)).step v=(chain ms).step (m.step v) := m.composed _ _

theorem idle (v : Word) : (chain []).step v=v := Machine.same v

def halted (v : Word) := v[5]?.getD false=false

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial
