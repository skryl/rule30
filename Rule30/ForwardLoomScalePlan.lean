import Rule30.ForwardLoomScaleSilent

/-! Match the delay from 27 tests to three displacements of
a Weigh crossing. Two extra crossings separate the silent case. -/
namespace Rule30.ForwardLoom.Scale
open Weave Weave.Block

def expand : Script → Script
  | [] => []
  | none::w => none::expand w
  | some a::w => List.replicate 27 (some a)++expand w

theorem repeat_one (n : Nat) (a : Bool) (w : Script) (s : Bool) :
    score (List.replicate n (some a)++w) s=n*points (some a) s+score w s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,score,update,ih,Nat.succ_mul]
    omega

theorem tally (w : Script) (s : Bool) : score (expand w) s=27*score w s := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | none => simp only [expand,score,update,points,Nat.zero_add]; exact ih (!s)
    | some a => rw [expand,repeat_one,ih,score,update];omega

theorem slack (w : Script) : base w≤width (program w) := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons a w ih =>
    have g : Weave.clock a≤width (command a) := by
      cases a with
      | none => decide
      | some a => cases a <;> decide
    rw [show program (a::w)=command a++program w from rfl,width_add,base]
    exact Nat.add_le_add g ih

def track (n : Nat) := List.replicate n weigh

theorem size (n : Nat) :
    width (track n)=1401*n ∧ time (track n) false=1095*n ∧ state (track n) false=false := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    rw [show track (n+1)=weigh::track n from List.replicate_succ,
      width,time,state,show shift weigh false=false from rfl,ih.1,ih.2.1,ih.2.2,
      show span weigh=1401 from rfl,show delay weigh false=1095 from rfl]
    simp only [Nat.mul_succ,Nat.add_comm,and_self]

def line (w : Script) (n : Nat) := closed (expand w)++track n
def wire (w : Script) (k : Nat) := line w (3*k)
def stop (w : Script) (k : Nat) := 1085+base (expand w)+4203*k
def start (w : Script) : Int :=
  ↑(width (closed (expand w)))-1085-↑(base (expand w))

theorem size_line (w : Script) (n : Nat) :
    width (line w n)=width (closed (expand w))+1401*n := by
  rw [line,width_add,(size n).1]

theorem origin (w : Script) : 0<start w := by
  have := slack (expand w)
  rw [start,closed,width_add,show width [erase]=1293 from rfl]
  omega

theorem geometry (w : Script) (k : Nat) :
    start w-↑(width (wire w k))= -↑(stop w k) := by
  rw [start,wire,size_line,stop]
  omega

theorem timing (w : Script) (n : Nat) (s : Bool) :
    state (line w n) s=false ∧
    duration (line w n) s=1697+base (expand w)+918*score w s+1095*n := by
  obtain ⟨a,b⟩ := normalized (expand w) s
  rw [tally,duration] at b
  rw [line,duration,time_add,state_add,a,(size n).2.1,(size n).2.2]
  exact ⟨rfl,by omega⟩

theorem bound (w : Script) (s : Bool) (k : Nat) (h : k≤score w s) :
    stop w k+612≤duration (wire w k) s := by
  rw [wire,(timing w (3*k) s).2,stop]
  omega

end Rule30.ForwardLoom.Scale
