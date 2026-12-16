import Rule30.TagRelayApexShuttleCausal

/-! The two X/Y records are independently renewable. A replacement on
either of two consecutive interior visits sets its own new tail digit.
Two pops later that digit selects an operation at the same physical pin,
even across arbitrary interventions on the other record. -/
namespace Rule30.TagRelay.Apex.Pin.Shuttle
open ForwardLoom.Bobbin
open Fifo (State Digit)
open HiddenTile.Holly.Home.Sixteen (Nibble)
open Serial (Edits)
open Retry (sent delivered)
set_option Elab.async false

def record (a : Bool) : Digit := if a then 2 else 1
def pair (a b : Bool) := State.mk 0 [record a,record b]
def Interior (e : Edits) := ∀n,n%9=0 → e n=none

theorem encode_pair (a b : Bool) :
    Fifo.scan 0 (Logic.bit a++Logic.bit b)=pair a b := by cases a <;> cases b <;> rfl

theorem admits_pair (a b : Bool) : Accepts (Logic.bit a++Logic.bit b) := by
  rw [covered]
  exact (by decide +kernel : ∀u v : Bool,fifo 0 (startPhase (Logic.bit u++Logic.bit v))=
    Fifo.scan 0 (Logic.bit u++Logic.bit v)) a b

theorem open_pair (a b : Bool) : enabled (pair a b)=true := by decide +revert +kernel

theorem rotate (a b : Bool) : Fifo.pop (pair a b)=pair b (!a) := by decide +revert +kernel

theorem put (c : Slot) (a b u : Bool) (l : c≠0) :
    execute c (pair a b) u=pair b u := by decide +revert +kernel

variable {x : Row} {e : Edits} {i : Nibble} {n : Nat} {a b : Bool}

theorem sent_pair (h : Valid i e n) (p : position i e n=pair a b) :
    sense (state i e n)=(!a) := by
  have z : enabled (position i e n)=true := p.symm ▸ open_pair _ _
  rw [raw _ _ h z,←position,p]
  cases a <;> rfl

theorem shift (d : Interior e) (h : Valid i e n) (p : position i e n=pair a b) :
    Valid i e (n+1) ∧ position i e (n+1)=pair b ((e n).getD (!a)) := by
  by_cases u : slot n=0
  · have z := d n (congrArg Fin.val u)
    have m := unedited h z
    rw [m.2,p,rotate,z]
    exact ⟨m.1,rfl⟩
  have z := next_step h (Or.inl (by rw [p,open_pair]))
  rw [z.2,p,put _ _ _ _ u,sent_pair h p]
  exact ⟨z.1,rfl⟩

theorem remains (l : used 0 i=true) (p : fifo 0 i=pair a b)
    (d : Interior e) (j : Nat) :
    Valid i e j ∧ ∃u v,position i e j=pair u v := by
  induction j with
  | zero => exact ⟨l,a,b,p⟩
  | succ j ih =>
    obtain ⟨m,u,v,z⟩ := ih
    have h := shift d m z
    exact ⟨h.1,v,_,h.2⟩

theorem enabled_pair (l : used 0 i=true) (p : fifo 0 i=pair a b) (d : Interior e) :
    Legal i e := by
  intro j
  obtain ⟨_,_,_,h⟩ := remains l p d j
  exact Or.inl (by rw [h,open_pair])

/-- Every pair of consecutive delivered bits has become the entire
live FIFO by the second return. Both choices then control fresh pops. -/
theorem independent (g : Prepared x i) (p : fifo 0 i=pair a b)
    (d : Interior e) (j : Nat) :
    inspect x e (j+2)=pair (delivered x e j) (delivered x e (j+1)) ∧
    sent x e (j+2)= !(delivered x e j) ∧ sent x e (j+3)= !(delivered x e (j+1)) := by
  obtain ⟨m,u,v,z⟩ := remains g.2 p d j
  obtain ⟨m1,z1⟩ := shift d m z
  obtain ⟨m2,z2⟩ := shift d m1 z1
  obtain ⟨m3,z3⟩ := shift d m2 z2
  rw [inspect_eq g,Spool.selected_value,Spool.selected_value,signal g e j,signal g e (j+1),
    sent_pair m z,sent_pair m1 z1,signal g,signal g]
  exact ⟨z2,sent_pair m2 z2,sent_pair m3 z3⟩

theorem forever (g : Prepared x i) (p : fifo 0 i=pair a b)
    (d : Interior e) (t : Nat) : ¬Stamp.detector.fires (Lamp.trace x e t) := by
  rw [alarm g (enabled_pair g.2 p d)]
  rintro ⟨j,_,l⟩
  obtain ⟨_,_,_,h⟩ := remains g.2 p d j
  rw [h] at l
  exact List.noConfusion l

theorem quiet_control (g : Prepared x 8) (t : Nat) :
    ¬Stamp.detector.fires (run x t) := by
  rw [←Lamp.raw]
  exact forever g (a:=false) (b:=false) rfl (fun _ _ => rfl) t

end Rule30.TagRelay.Apex.Pin.Shuttle
