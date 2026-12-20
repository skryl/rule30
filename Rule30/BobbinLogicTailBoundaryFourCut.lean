import Rule30.BobbinLogicTailBoundaryFour

/-! Read one payload and its generated low suffix. The only memory
carried into the next cut consists of the raw offspring, two phase
indices, and the pending state 0. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Boundary.Four
open HiddenTile.Ivy.Fifo (Word)
open Action (rep)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

def wait (p : Digit) (s : Mode) : Nat → Digit × Mode
  | 0 => (p,s)
  | n+1 => wait (p+1) (table p false s) n

theorem reset (p : Digit) (s : Mode) (i : PC) :
    wait p s (pad i).length=(p+delta i,0) := by decide +revert +kernel

theorem lows (p : Digit) (s : Mode) (i : PC) (w : Word) (n : Nat) :
    let x : Cell := (⟨p,s,i⟩,List.replicate n false++w)
    run x n=(⟨(wait p s n).1,(wait p s n).2,i⟩,w) ∧ Quiet x n := by
  induction n generalizing p s with
  | zero => exact ⟨rfl,fun _ h => by cases h⟩
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (p+1) (table p false s)
    dsimp only
    rw [List.replicate_succ,List.cons_append]
    constructor
    · rw [run,wait]
      simpa only [next,tick,emit,if_false,Bool.false_and,Bool.false_eq_true,
        List.append_nil] using a
    · apply Quiet.step (by simp [read,flag])
      simpa [next,tick,emit] using b

structure Cut where
  pos : Digit
  pc : PC
  data : Word

def enter (x : Cut) : Cell := (⟨x.pos,0,x.pc⟩,x.data)
def width (x : Cut) := x.data.length+(pad x.pc).length
def view (x : Cut) : State :=
  let s := scan x.pos x.data
  ⟨s.write+delta x.pc,s.ones⟩
def rotate (x : Cut) : Cut := ⟨(view x).write,x.pc+1,children (view x).ones⟩
def Good (x : Cut) := ∃t,t<10 ∧ test 10 x.data=(t,true)
def Clear (x : Cut) := Good x ∧ (x.pc≠1 ∨ (view x).ones.head?=some 1)

theorem rotate.view (x : Cut) :
    view (rotate x)=⟨(turn (view x)).write+delta (x.pc+1),(turn (view x)).ones⟩ := rfl

private theorem open0 (p : Digit) : agrees p 0 10=true := by decide +revert

theorem first {x : Cut} (h : Good x) :
    ∃s,run (enter x) x.data.length=
      (⟨(scan x.pos x.data).write,s,x.pc+1⟩,pad x.pc++children (view x).ones) := by
  obtain ⟨t,l,e⟩ := h
  obtain ⟨s,q⟩ := payload e l [] x.pos 0 x.pc (by decide) (open0 _)
  rw [List.append_nil,List.nil_append] at q
  exact ⟨s,q⟩

theorem advance {x : Cut} (h : Good x) : run (enter x) (width x)=enter (rotate x) := by
  obtain ⟨s,q⟩ := first h
  rw [width,run.add,q]
  have r := (lows (scan x.pos x.data).write s (x.pc+1) (children (view x).ones)
    (15+(delta x.pc).val)).1
  have g := reset (scan x.pos x.data).write s x.pc
  rw [pad,List.length_replicate] at g ⊢
  rw [g] at r
  exact r

theorem silent {x : Cut} (h : Clear x) : Quiet (enter x) (width x) := by
  obtain ⟨s,q⟩ := first h.1
  obtain ⟨⟨t,_,e⟩,v⟩ := h
  rw [width]
  apply Quiet.add
  · have u := guarded e [] x.pos 0 x.pc (by decide) (open0 _) (Or.inr v)
    rw [List.append_nil] at u
    exact u
  · rw [q,pad,List.length_replicate]
    exact (lows _ _ _ _ _).2

def after (x : Cut) : Nat → Cut
  | 0 => x
  | n+1 => rotate (after x n)

def time (x : Cut) : Nat → Nat
  | 0 => 0
  | n+1 => time x n+width (after x n)

theorem after.add (x : Cut) (m n : Nat) : after x (m+n)=after (after x m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ,after,ih];rfl

theorem prepare {x : Cut} {n : Nat} (h : ∀i,i<n → Clear (after x i)) :
    run (enter x) (time x n)=enter (after x n) ∧ Quiet (enter x) (time x n) := by
  induction n with
  | zero => exact ⟨rfl,fun _ l => by cases l⟩
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (fun i l => h _ (by omega))
    have c := h n (by omega)
    rw [time,run.add,a,advance c.1]
    refine ⟨rfl,b.add ?_⟩
    rw [a]
    exact silent c

def init (n : Nat) : Cut := ⟨0,8,copies packet n++[false,false]⟩

theorem initial (n : Nat) : view (init n)=⟨4,rep unit n⟩ := by
  rw [view,init,scan.append,packets,Energy.install,pre]
  change State.mk 4 (rep unit n++[])=_
  rw [List.append_nil]

theorem init.good (n : Nat) (l : 0<n) : Good (init n) := by
  have t (m : Nat) : test 2 (copies packet m)=(2,true) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [copies]
      exact test.append (t:=2) (by decide +kernel) ih
  cases n with
  | zero => contradiction
  | succ n =>
    refine ⟨4,by decide,?_⟩
    rw [init,copies]
    exact test.append (t:=2) (test.append (t:=2) (by decide +kernel) (t n)) rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Boundary.Four
