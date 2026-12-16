import Rule30.TagRelayApexShuttleSource

/-! W X writes [2,3] behind the older 1. The first generated 2
is the head two pops later. Its pin selects a new 1 or 2 at the
back. The former drains the queue and the latter recycles forever.
A first pin change on X X induces the same expansion and decision. -/
namespace Rule30.TagRelay.Apex.Pin.Shuttle
open ForwardLoom.Bobbin
open Fifo (State)
open HiddenTile.Holly.Home.Sixteen (Nibble)
open Serial (Edits)
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 12000000

/-- False starts from W X. True starts from X X and changes the
first high decision to a W expansion. -/
def initial (change : Bool) : Nibble := if change then 8 else 15
def controls (change rescue : Bool) : Edits := fun n =>
  if n=0 ∧ change then some false else if n=2 ∧ rescue then some true else none

def result (change rescue : Bool) := position (initial change) (controls change rescue)
def splitQueue (rescue : Bool) : State := ⟨0,[3,2,if rescue then 2 else 1]⟩

theorem admitted (change : Bool) : used 0 (initial change)=true := by decide +revert +kernel

theorem first (change rescue : Bool) :
    result change rescue 0=Fifo.scan 0 ((if change then X else W)++X) ∧
    result change rescue 1=⟨0,[1,2,3]⟩ ∧
    result change rescue 2=⟨0,[2,3,2]⟩ ∧
    result change rescue 3=splitQueue rescue := by decide +revert +kernel

theorem legal (change rescue : Bool) : Legal (initial change) (controls change rescue) := by
  intro n
  by_cases a : n<3
  · exact (by decide +kernel : ∀b c : Bool,∀r : Fin 3,
      enabled (result b c r.val)=true ∨ controls b c r.val=none) change rescue ⟨n,a⟩
  exact Or.inr (by simp [controls,show n≠0 by omega,show n≠2 by omega])

theorem later (change rescue : Bool) (n : Nat) :
    result change rescue (3+n)=pops (splitQueue rescue) n := by
  induction n with
  | zero => exact (first _ _).2.2.2
  | succ n ih =>
    have h := unedited (valid (admitted change) (legal change rescue) (3+n))
      (by simp [controls,show 3+n≠2 by omega])
    rw [Nat.add_succ,result,h.2,←result,ih,pops]

theorem exhausted (change rescue : Bool) (n : Nat) :
    (result change rescue n).ones=[] ↔ rescue=false ∧ 10≤n := by
  by_cases a : n<10
  · have l := (by decide +kernel : ∀b c : Bool,∀j : Fin 10,
      (if j.val<3 then result b c j.val else pops (splitQueue c) (j.val-3)).ones≠[])
      change rescue ⟨n,a⟩
    dsimp only at l
    split at l
    · exact iff_of_false l (by omega)
    rw [←later change,Nat.add_sub_of_le (by omega)] at l
    exact iff_of_false l (by omega)
  have z : pops (splitQueue rescue) 7=(if rescue then ⟨1,[2,2]⟩ else empty) :=
    by cases rescue <;> decide +kernel
  have fixed (j : Nat) :
      pops (if rescue then ⟨1,[2,2]⟩ else empty) j=(if rescue then ⟨1,[2,2]⟩ else empty) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [pops,ih];cases rescue <;> rfl
  rw [show n=3+(7+(n-10)) by omega,later,pops_add,z,fixed]
  cases rescue <;> simp [empty] <;> omega

variable {x : Row} {change : Bool}

theorem emitted (g : Prepared x (initial change)) (rescue : Bool) :
    Retry.sent x (controls change rescue) 0=change ∧
    Retry.sent x (controls change rescue) 2=false ∧
    Retry.delivered x (controls change rescue) 2=rescue := by
  rw [Spool.selected_value,signal g,signal g]
  exact (by decide +kernel : ∀b c : Bool,sense (state (initial b) (controls b c) 0)=b ∧
    sense (state (initial b) (controls b c) 2)=false ∧
    (controls b c 2).getD (sense (state (initial b) (controls b c) 2))=c) change rescue

theorem written (g : Prepared x (initial change)) (rescue : Bool) :
    inspect x (controls change rescue) 1=⟨0,[1,2,3]⟩ ∧
    inspect x (controls change rescue) 2=⟨0,[2,3,2]⟩ ∧
    inspect x (controls change rescue) 3=splitQueue rescue ∧
    inspect x (controls change rescue) 4=⟨1,[2,if rescue then 2 else 1]⟩ := by
  simp only [inspect_eq g]
  have h := later change rescue 1
  refine ⟨(first _ _).2.1,(first _ _).2.2.1,(first _ _).2.2.2,h.trans ?_⟩
  cases rescue <;> rfl

theorem outcome (g : Prepared x (initial change)) (rescue : Bool) (t : Nat) :
    Stamp.detector.fires (Lamp.trace x (controls change rescue) t) ↔
      rescue=false ∧ ∃n,t=541959*n ∧ 10≤n := by
  rw [alarm g (legal _ _)]
  constructor
  · rintro ⟨n,u,h⟩
    have p := (exhausted change rescue n).mp h
    exact ⟨p.1,n,u,p.2⟩
  rintro ⟨a,n,u,l⟩
  exact ⟨n,u,(exhausted change rescue n).mpr ⟨a,l⟩⟩

theorem no_extra (g : Prepared x (initial change)) (rescue : Bool) (t : Nat) (j : Int) :
    Lamp.trace x (controls change rescue) (t+1) j≠
      Rule30.step (Lamp.trace x (controls change rescue) t) j ↔
    j=42512 ∧ ((change=true ∧ t+1=440031) ∨ (rescue=true ∧ t+1=1523949)) := by
  rw [Lamp.transition]
  have d := emitted g rescue
  constructor
  · rintro ⟨n,p,q,h⟩
    unfold controls at h
    split at h
    · rename_i u
      exact ⟨q,Or.inl ⟨u.2,by rw [p,u.1];rfl⟩⟩
    split at h
    · rename_i u
      exact ⟨q,Or.inr ⟨u.2,by rw [p,u.1];rfl⟩⟩
    exact False.elim (Option.noConfusion h)
  rintro ⟨q,⟨p,h⟩|⟨p,h⟩⟩
  · exact ⟨0,h,q,by rw [d.1,p];rfl⟩
  exact ⟨2,h,q,by rw [d.2.1,p];rfl⟩

end Rule30.TagRelay.Apex.Pin.Shuttle
