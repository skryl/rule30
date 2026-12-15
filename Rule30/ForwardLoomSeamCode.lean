import Rule30.ForwardLoomSeamContact

/-! A fixed 20-tick frame for each free bit, followed by one
unconditional test. The initial western strip is obtained by inverse
Rule 30 from the frames. There is no simulated phase calculation
in the installer. -/
namespace Rule30.ForwardLoom.Seam
open Watched Watched.Control

def packet (b : Bool) : List Nat :=
  if b then [7,3,3,3] else [3,3,3,3,3]

def blocks : Word → List Nat
  | [] => packet true
  | b::w => packet b++blocks w

def script (w : Word) := plan (blocks w)
def restBits : Word → Word
  | [] => frame true
  | b::w => frame b++script w
def machine (w : Word) (x : Nat) := cell (script w) x

def total (w : Word) := 20*(w.length+1)
def code := encoding blocks (fun _ => 106)
def seed (w : Word) := machine w 106

theorem shape (w : Word) : script w=op 3++restBits w := by
  cases w with
  | nil => rfl
  | cons b w => cases b <;> rfl

theorem pulse (b : Bool) : plan (packet b)=op 3++frame b := by cases b <;> rfl

theorem duration (w : Word) : (plan (blocks w)).length=total w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [blocks,plan,List.flatMap_append,List.length_append,←plan,←plan,pulse,ih,total,total,List.length_cons]
    have d : (op 3++frame b).length=20 := rfl
    omega

theorem installed (w : Word) : code.row w=seed w := by
  exact encoded blocks (fun _ => 106) w (by rw [duration];unfold total;omega)

theorem rank : Holds 106 true := by unfold Holds inside;decide

theorem boundary (w : Word) : code.start w=1-310*↑(w.length+1:Nat) := by
  change base (blocks w)=_
  rw [base,width,span,duration,total]
  omega

theorem sensor (w : Word) : tape (script w) 0=false := by rw [shape];rfl

theorem empty : tape [] 0=false := by decide +kernel

theorem lock (w : Word) (x : Nat) (q : Bool) (h : Holds x (!q)) :
    ∃y,Holds y q ∧ Gap (machine w x) 4 (cell (restBits w) y) := by
  rw [machine,shape]
  obtain ⟨y,g,f⟩ := invert h (restBits w)
  rw [Bool.not_not] at g
  exact ⟨y,g,f⟩

theorem exchange {x : Nat} (u : Holds x true) :
    ∃y,Holds y false ∧ ∀cs : Word,Gap (cell (frame true++cs) x) 16 (cell cs y) := by
  obtain ⟨e,l,v⟩ := checks true
  have r := uniform u _ e
  rw [l,v] at r
  obtain ⟨y,g,t⟩ := r
  exact ⟨y,(accepted g).1,t⟩

theorem update {x : Nat} {q b : Bool} (u : Holds x (!q)) (e : hit q b=false) :
    ∃y,Holds y (!(turn q b)) ∧
      ∀v : Word,Gap (machine (b::v) x) 20 (machine v y) := by
  obtain ⟨a,t,r⟩ := toggle u
  rw [Bool.not_not] at t
  cases b
  · obtain ⟨y,g,f⟩ := suspend t
    rw [turn,if_neg (by decide),Bool.not_not]
    refine ⟨y,g,fun v => ?_⟩
    rw [machine,shape,restBits]
    exact (r _).trans (f (script v))
  cases q
  · contradiction
  obtain ⟨y,g,f⟩ := exchange t
  refine ⟨y,g,fun v => ?_⟩
  rw [machine,shape,restBits]
  exact (r _).trans (f (script v))

end Rule30.ForwardLoom.Seam
