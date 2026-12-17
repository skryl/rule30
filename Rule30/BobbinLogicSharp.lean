import Rule30.BobbinLogicResult

/-! The option count for n Weave input letters is sharp. One positive
sweep per option suffices if a separate layout for every possible
prefix is allowed. Its right flank explicitly preloads the reply.
This is an endpoint construction, not an iterative simulation. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Block
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
set_option Elab.async false

namespace Menu

def cell (d : Digit) (b : Bool) : Tape := [if b then d else 0]
def data (d : Digit) (w : Word) := w.flatMap (cell d)

theorem visible (w : Word) : send 0 (data 2 w)=⟨0,data 1 w⟩ := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [data,List.flatMap_cons,send.append,←data,show (send 0 (cell 2 b)).write=0 by
      cases b <;> rfl,ih]
    cases b <;> rfl

def choice (both : Bool) (n i : Nat) : Change where
  before := ⟨0,[],cell 2,data 2 (reply both n i)⟩
  after := ⟨0,data 1 (ask both n i),cell 1,[]⟩
  apart := by change [1,0]≠([0,1] : Tape);decide

theorem installs (both : Bool) (n i : Nat) (tail : Word) :
    let c := choice both n i
    turns (c.before.load (ask both n i++tail)) 1=c.after.load (tail++reply both n i) := by
  dsimp only [choice,Layout.load,Layout.code]
  rw [List.nil_append,List.append_nil]
  change send 0 (data 2 (ask both n i++tail)++data 2 (reply both n i))=
    ⟨0,data 1 (ask both n i)++data 1 (tail++reply both n i)⟩
  have join (d : Digit) (u v : Word) : data d u++data d v=data d (u++v) :=
    List.flatMap_append.symm
  rw [join,visible,List.append_assoc,join]

theorem covers (P : Word) (both : Bool) (n i : Nat) (tail : Word) :
    (choice both n i).realizes 1 (ask both n i++tail)
      (target (Shape.table P) n (ask both n i++tail)) := by
  rw [target,steps]
  exact congrArg State.ones (installs both n i tail)

theorem all (n : Nat) (v : Word) (l : n≤v.length) :
    ∃i,i<2^n ∧ ∃t,Weave.input v=ask false n i++t := by
  induction n generalizing v with
  | zero => exact ⟨0,by decide,Weave.input v,rfl⟩
  | succ n ih =>
    cases v with
    | nil => simp at l
    | cons b v =>
      obtain ⟨i,h,t,e⟩ := ih v (by rw [List.length_cons] at l;omega)
      let j := 2*i+(if b then 1 else 0)
      refine ⟨j,by rw [Nat.pow_succ];unfold j;split <;> omega,t,?_⟩
      have a : j/radix false=i := by change j/2=i;unfold j;split <;> omega
      have d : decide (j%2=1)=b := by cases b <;> simp [j] <;> omega
      rw [Weave.input,List.flatMap_cons,←Weave.input,e,ask,message,←ask,a,d,List.append_assoc]
      cases b <;> rfl

/-- A matching number of endpoint formats, valid on all longer
Weave inputs as well. Each positive sweep has the right phase. -/
theorem sharp (P : Word) (n : Nat) :
    ∃cs : List Change,cs.length=2^n ∧
      ∀v,n≤v.length → ∃c∈cs,c.realizes 1 (Weave.input v)
        (target (Shape.table P) n (Weave.input v)) := by
  refine ⟨(List.range (2^n)).map (choice false n),by simp,?_⟩
  intro v l
  obtain ⟨i,r,t,e⟩ := all n v l
  rw [e]
  exact ⟨_,List.mem_map.mpr ⟨i,List.mem_range.mpr r,rfl⟩,covers P false n i t⟩

end Menu
end Rule30.ForwardLoom.Bobbin.Fifo.Block
