import Rule30.CopperLyreProgram

/-! Two complete passes, including both appendant writes by the first generated flag. -/
namespace Rule30.Copper.Lyre
open Rotor.Front.Pair.Compass
open Queue.Flare
open Queue.Flare.Drift
open Queue.Flare.Drift.Meet
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Center.Reverse (word)
set_option Elab.async false

open CTS (Program Config initial next)
open Queue.Flare.Focus.Path (plus)

def emit (b : Bool) : Word := if b then flag++flag else low
def grandchildren (w : Word) := w.flatMap emit
def zeros (i : Nat) : Word := List.replicate i false
def rowOf (i : Nat) := input (zeros i)
def Head (w : Word) (i : Nat) (v : Word) : Prop :=
  ∃u,source w i=initial table (v++u)
def Mark (w : Word) (i : Nat) := Head w i flag

theorem twice (w v : Word) :
    pops (children w++v) w.length=initial table (v++grandchildren w) := by
  induction w generalizing v with
  | nil => rw [show grandchildren []=[] from rfl,List.append_nil];rfl
  | cons b w ih =>
    have h (u : Word) : pops (child b++u) 1=initial table (u++emit b) := by
      cases b
      · exact lowStep u
      exact flagStep u
    rw [List.length_cons,show children (b::w)=child b++children w from rfl,
      List.append_assoc,Nat.add_comm,split _ _ _ _ (h _),List.append_assoc,
      ih,show grandchildren (b::w)=emit b++grandchildren w from rfl,List.append_assoc]

theorem second (w : Word) (i : Nat) :
    source w (2*w.length+i)=pops (grandchildren w) i := by
  have h := twice w []
  rw [List.append_nil,List.nil_append] at h
  rw [show 2*w.length+i=w.length+(w.length+i) by omega,regenerated]
  exact split _ _ _ _ h

theorem zerosStep (k : Nat) : zeros (k+1)=false::zeros k := List.replicate_succ

theorem sameLow (i : Nat) :
    children (zeros i)=rowOf i ∧ grandchildren (zeros i)=rowOf i := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    rw [zerosStep]
    change low++children (zeros i)=low++rowOf i ∧ low++grandchildren (zeros i)=low++rowOf i
    rw [ih.1,ih.2]
    exact ⟨rfl,rfl⟩

theorem rotate (i : Nat) (v : Word) :
    pops (rowOf i++v) i=initial table (v++rowOf i) := by
  have h := sweep (zeros i) v
  rw [show (zeros i).length=i by simp [zeros],(sameLow i).1] at h
  exact h

theorem lead (i : Nat) (v : Word) :
    children (zeros i++v)=rowOf i++children v ∧
    grandchildren (zeros i++v)=rowOf i++grandchildren v := by
  have h := sameLow i
  unfold grandchildren children at *
  simp only [List.flatMap_append,h,and_self]

theorem front (i : Nat) (v : Word) :
    source (zeros i++v) ((zeros i++v).length+i)=initial table (children v++rowOf i) ∧
    source (zeros i++v) (2*(zeros i++v).length+i)=
      initial table (grandchildren v++rowOf i) := by
  rw [regenerated,second,(lead i v).1,(lead i v).2,rotate,rotate]
  exact ⟨rfl,rfl⟩

variable {w : Word} {j : Nat}

theorem parent (e : w=zeros j++true::u) :
    ∃v,source w (w.length+j)=initial table (flag++v) ∧
      source w (w.length+j+1)=initial table (v++(flag++flag)) := by
  have h := (front j (true::u)).1
  rw [←e,show children (true::u)=flag++children u from rfl,List.append_assoc] at h
  refine ⟨_,h,?_⟩
  exact (split _ _ _ 1 h).trans (flagStep _)

theorem twins (e : w=zeros j++true::u) :
    ∃v,source w (2*w.length+j)=initial table (flag++flag++v) := by
  have h := (front j (true::u)).2
  rw [←e,show grandchildren (true::u)=(flag++flag)++grandchildren u from rfl,
    List.append_assoc (flag++flag)] at h
  exact ⟨_,h⟩

end Rule30.Copper.Lyre
