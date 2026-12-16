import Rule30.DoubleRelayBobbinTrackNineMixed

/-! Two passes with live data. An arbitrary binary control word occupies skipped records. Its population still changes the time of the next sweep. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Nine
open HiddenTile.Ivy.Fifo (Word)
open Weave (State)
open Timing (ones)
set_option Elab.async false
variable {e u w : Word} {a b : Bool} {i j k m n t d : Nat}

def extent (e : Word) (m : Nat) := e.length+m
def width (e : Word) (m : Nat) := 4*extent e m+5
def controls (e : Word) := e.flatMap (fun a => [a,true])
def program (b : Bool) (e : Word) (m : Nat) : Word :=
  false::b::(controls e ++ full (2*m+1))
def result (b : Bool) (e : Word) (m : Nat) := emit P b ++ full (9*extent e m)

structure Layout (w : Word) (b : Bool) (e : Word) (m : Nat) : Prop where
  size : w.length=width e m
  select : thin w=program b e m
  positive : 5≤extent e m
  room : 4*e.length≤extent e m
  power : ∃k,9*extent e m+1=2^k

theorem controlLength (e : Word) : (controls e).length=2*e.length := by
  induction e with
  | nil => rfl
  | cons a e ih =>
    rw [controls,List.flatMap_cons,List.length_append,←controls,ih,
      show [a,true].length=2 from rfl,List.length_cons]
    omega

theorem size (b : Bool) (e : Word) (m : Nat) :
    (program b e m).length=2*extent e m+3 := by
  rw [program,List.length_cons,List.length_cons,List.length_append,controlLength,length,extent]
  omega

theorem count (b : Bool) (e : Word) (m : Nat) :
    ones (program b e m)=b.toNat+ones e+e.length+2*m+1 := by
  have c : ones (controls e)=ones e+e.length := by
    induction e with
    | nil => rfl
    | cons a e ih =>
      rw [controls,List.flatMap_cons,←controls]
      cases a <;> simp [ones] at ih ⊢ <;> omega
  have f : ones (full (2*m+1))=2*m+1 := by simp [ones,full,List.filter_replicate]
  cases b <;> simp [program,ones] at c f ⊢ <;> omega

theorem selected (b : Bool) (e : Word) (m : Nat) :
    thin (program b e m).tail=b::full (extent e m) := by
  induction e generalizing b with
  | nil =>
    change thin (b::full (2*m+1))=b::full (extent [] m)
    rw [show full (2*m+1)=true::full (2*m) by simp [full,List.replicate_succ],
      thin,halves,show (2*m+1)/2=extent [] m by simp [extent];omega]
  | cons a e ih =>
    change thin (b::a::(program true e m).tail)=_
    rw [thin,ih,show extent (a::e) m=extent e m+1 by simp [extent];omega]
    simp [full,List.replicate_succ]

theorem next (b : Bool) (e : Word) (m : Nat) :
    (machine P).turn (true,program b e m)=(false,result b e m) := by
  rw [substitute,size,selected,show (2*extent e m+3)%2=1 by omega,List.flatMap_cons,grows]
  rfl

end Rule30.DoubleRelay.Bobbin.Track.Nine
