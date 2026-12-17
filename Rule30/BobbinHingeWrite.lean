import Rule30.BobbinHingeControl

/-! An observed command includes its full queue, phase and optional appendant, and the physical queue immediately following it. -/
namespace Rule30.ForwardLoom.Bobbin.Hinge
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (Tape State phase scan turns stamp)
open Rotor.Front.Pair.Compass
open Copper.GuardDuet (Board)
set_option Elab.async false
set_option maxRecDepth 12000

open HiddenTile.Ivy.Fifo (table tick takeOne)
variable (p : Test) (x : Word) {i : Nat} {k : Fifo.Digit} {b : Bool} {v : Word}

structure Command (i : Nat) (k : Fifo.Digit) (b : Bool) (v : Word) : Prop where
  atPhase : phase i=k
  job : table source i=v
  input : (line source (p.input x) i).head?=some b
  append : ∃u,seen p x i (b::u) ∧ seen p x (i+1) (u++(if b then v else []))

theorem command (a : active p x (i+1)) (r : phase i=k)
    (h : (line source (p.input x) i).head?=some b) (s : Fifo.birth k=v) :
    Command p x i k b v := by
  have q : table source i=v := (congrArg Fifo.birth r).trans s
  have g : active p x i := fun j e => a _ (Nat.lt_succ_of_lt e)
  refine ⟨r,q,h,?_⟩
  cases u : line source (p.input x) i with
  | nil => rw [u] at h;contradiction
  | cons d w =>
    rw [u] at h
    have e : d=b := Option.some.inj h
    rw [e] at u
    refine ⟨w,read p x g u,read p x a ?_⟩
    rw [tick,u,q]
    cases b <;> simp [takeOne]

theorem elapsed (a : active p x i) : i≤time p x i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have e : active p x i := fun j h => a _ (Nat.lt_succ_of_lt h)
    exact Nat.lt_of_le_of_lt (ih e) (earlier _ _ a (Nat.lt_succ_self _))

theorem finalQueue (a : p.accept x=true) :
    ∃i,launch p x<i ∧ time p x (launch p x)<time p x i ∧
      seen p x i [] ∧ (∀ j,j<i → ¬seen p x j []) ∧
      time p x i<(rig p x).opening-date p x 0 ∧
      (rig p x).opening-date p x 0<crossing p x ∧ crossing p x<triggerAt p x ∧
      triggerAt p x<due p x ∧ Watched.Control.First (row p x) (due p x) := by
  obtain ⟨j,u,h,c,l,_⟩ := completion _ _ a
  have b := times p x
  have g := early p x
  have e : (rig p x).trigger<(rig p x).due := by
    unfold Board.due Copper.GuardCompact.due
    omega
  refine ⟨j,c,earlier p x u c,read p x u h,?_,l,?_,?_,?_,report _ _ a⟩
  · intro i f w
    have z : active p x i := fun m v => u m (Nat.lt_trans v f)
    exact u _ f ((unique p x z _ _).mp w).2.symm
  · unfold crossing
    omega
  · unfold crossing triggerAt
    omega
  unfold triggerAt due
  omega


end Rule30.ForwardLoom.Bobbin.Hinge
