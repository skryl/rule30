import Rule30.BobbinWeftInput

/-! The true phase-two command writes X. This very X returns as
the full queue. Its high writes the last zero before exhaustion. -/
namespace Rule30.ForwardLoom.Bobbin.Weft
open HiddenTile.Ivy.Fifo (Word line tick table takeOne)
open Fifo (phase scan children)
set_option Elab.async false

def Hit (x : Word) (j : Nat) (g : Bool) (v : Word) :=
  phase j=2 ∧ line source x j=output g v

variable {j : Nat} {x v : Word} {g : Bool}

theorem phaseX {t : Nat} (h : phase t=2) : table source t=X := by
  change Fifo.birth (phase t)=_
  rw [h];rfl

theorem action (h : Hit x j g v) :
    ∃ y,line source x j=g::y ∧ line source x (j+1)=y++(if g then X else []) := by
  obtain ⟨y,e⟩ := flag g v
  have z := h.2.trans e
  refine ⟨y,z,?_⟩
  rw [tick,z,phaseX h.1]
  cases g <;> simp [takeOne]

theorem skipped (h : Hit x j false v) : ArrayAt x (j+2) (true::v) := by
  constructor
  · have a : j%5=2 := congrArg Fin.val h.1
    apply Fin.ext
    change (j+2)%5=4
    omega
  rw [tick,tick,h.2];rfl

theorem firstWrite (h : Hit x j true v) :
    line source x (j+1)=zeros (capacity v.length-1)++X := by
  rw [tick,h.2,phaseX h.1]
  have p : zeros (capacity v.length-1)=[false,false,false,false]++zeros (10*v.length+10) := by
    rw [show capacity v.length-1=10*v.length+10+4 by unfold capacity;omega]
    rfl
  rw [p];rfl

theorem returned (h : Hit x j true v) :
    let r := j+capacity v.length
    phase r=2 ∧ line source x r=X ∧
      line source x (r+1)=[true,false,false,false] ∧
      table source (r+1)=[false] ∧ line source x (r+2)=zeros 4 := by
  let r := j+capacity v.length
  have p : phase r=2 := by
    have a : j%5=2 := congrArg Fin.val h.1
    apply Fin.ext
    change (j+capacity v.length)%5=2
    unfold capacity
    omega
  have e := Fifo.sweep (firstWrite h)
  rw [lows,show children []=[] from rfl,List.append_nil,zeros,copies.length,
    show [false].length=1 from rfl,Nat.one_mul,
    show j+1+(capacity v.length-1)=r by unfold r capacity;omega] at e
  have y : line source x (r+1)=[true,false,false,false] := by rw [tick,e];rfl
  have a : table source (r+1)=[false] := by
    change Fifo.birth (phase (r+1))=_
    rw [phase.add,p];rfl
  exact ⟨p,e,y,a,by change line source x (r+1+1)=_;rw [tick,y,a];rfl⟩

theorem exactEnd (h : Hit x j g v) (t : Nat) :
    line source x t=[] ↔ g=true ∧ j+capacity v.length+6≤t := by
  cases g with
  | false =>
    exact iff_of_false (stays (skipped h) (List.cons_ne_nil _ _) t)
      (fun e => Bool.noConfusion e.1)
  | true =>
    let s := j+capacity v.length
    have e : line source x (s+2)=zeros 4 := (returned h).2.2.2.2
    have a : line source x (s+5)=[false] := by rw [tick,tick,tick,e];rfl
    have b : line source x (s+5+1)=[] := by rw [tick,a];rfl
    exact (Logic.first x (n:=s+5) (by rw [a];decide) b t).trans (and_iff_right rfl).symm

end Rule30.ForwardLoom.Bobbin.Weft
