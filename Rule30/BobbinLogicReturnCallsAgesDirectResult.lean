import Rule30.BobbinLogicReturnCallsAgesDirectCycle

/-! One extra sweep on the initial source tape aligns every command,
including exchanges of the stacks. No extra sweeps are inserted
between commands. The source is still the original binary tape. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Fold
open HiddenTile.Ivy.Fifo (Word line cursor takeOne table)
open Tail (Program value store rule)
open Tail.Direct (readout)
set_option Elab.async false

variable {p : CTS.Program} (d : Tail.Direct.Plan p)

theorem present (c : Program) (b : Bool) (x y : Word) :
    (turn (store c (b::x) y)).ones≠[] := by
  have g : value (b::x)>0 := by rw [value];cases b <;> simp [digit]
  obtain ⟨n,m⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt g)
  rw [store,Tail.loaded,m]
  exact List.cons_ne_nil _ _

theorem empty (i : Fin p.size) {x y : Word} (a : Tail.Normal x y) :
    (turn (readout d i x y)).ones=[] ↔ x++y=[] := by
  cases x with
  | nil => rw [a rfl];exact iff_of_true rfl rfl
  | cons b x =>
    rw [readout,if_neg (by simp)]
    exact iff_of_false (present (d.active i y.isEmpty) b x y) (by simp)

variable (h : Closed d)
include h

theorem settle (i : Fin p.size) (x y : Word) :
    ∃m s t,Tail.Normal s t ∧ x++y=s++t ∧
      turns (turn (Tail.Direct.act d i x y)) m=turn (readout d i s t) := by
  cases x with
  | cons b x => exact ⟨0,b::x,y,by simp [Tail.Normal],rfl,by simp [readout,turns]⟩
  | nil =>
    by_cases e : y=[]
    · subst y
      exact ⟨_,[],[],by simp [Tail.Normal],rfl,halt d h i⟩
    refine ⟨Tail.Direct.span (rule (p.rules i))+(81*y.length+81),y,[],by simp [Tail.Normal],by simp,?_⟩
    rw [readout,if_neg e]
    exact transfer d h i y e

theorem stage (w : Word) (t : Nat) :
    ∃n x y,t<n ∧ Tail.Normal x y ∧ line p w t=x++y ∧
      turns (scan 0 (Tail.Direct.tape d w)) n=turn (readout d (cursor p t) x y) := by
  induction t with
  | zero =>
    obtain ⟨m,x,y,a,b,c⟩ := settle d h (cursor p 0) w []
    rw [List.append_nil] at b
    exact ⟨1+m,x,y,by omega,a,b,by rw [Tail.Direct.installed,turns.add];exact c⟩
  | succ t ih =>
    obtain ⟨n,x,y,l,a,b,c⟩ := ih
    rw [HiddenTile.Ivy.Fifo.tick,b]
    cases x with
    | nil =>
      rw [a rfl]
      refine ⟨n+1,[],[],by omega,by simp [Tail.Normal],rfl,?_⟩
      rw [turns,c];rfl
    | cons bit x =>
      let i := cursor p t
      let r := rule (p.rules i)
      let y' := y++r bit
      obtain ⟨m,u,v,l',a',e⟩ := settle d h (Tail.advance p i) x y'
      refine ⟨n+Tail.Direct.span r+m,u,v,by unfold Tail.Direct.span;omega,l',?_,?_⟩
      · rw [←a',List.cons_append,takeOne]
        cases bit <;> simp [y',r,rule,table,i]
      rw [turns.add,turns.add,c,readout,if_neg (by simp),consume d h,←Tail.next]
      exact e

theorem binary (w : Word) (t : Nat) :
    ∃n x y,t<n ∧ Tail.Normal x y ∧ line p w t=x++y ∧
      Fifo.read (Tail.Direct.tape d w) (stamp (Tail.Direct.tape d w) n)=turn (readout d (cursor p t) x y) := by
  obtain ⟨n,x,y,l,a,b,c⟩ := stage d h w t
  exact ⟨n,x,y,l,a,b,by rw [Fifo.exact,c]⟩

theorem exhaustion (w : Word) :
    (∃t,line Bobbin.source (Tail.Direct.tape d w) t=[]) ↔ ∃t,line p w t=[] := by
  rw [Fifo.halt]
  constructor
  · rintro ⟨k,g⟩
    obtain ⟨n,x,y,r,a,b,c⟩ := stage d h w k
    have m := Sample.eventually g (n-k)
    rw [Nat.add_sub_of_le (Nat.le_of_lt r),c,empty d _ a,←b] at m
    exact ⟨k,m⟩
  rintro ⟨k,g⟩
  obtain ⟨n,x,y,_,a,b,c⟩ := stage d h w k
  exact ⟨n,by rw [c,empty d _ a,←b,g]⟩

omit h in
theorem verified (ok : check d=true) (w : Word) :
    (∃t,line Bobbin.source (Tail.Direct.tape d w) t=[]) ↔ ∃t,line p w t=[] :=
  exhaustion d (of_decide_eq_true ok) w

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Fold
