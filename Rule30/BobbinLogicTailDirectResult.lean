import Rule30.BobbinLogicTailDirectCycle
import Rule30.BobbinLogicTailResult

/-!
Conditional cyclic-tag simulation with three unframed controllers per
source phase and two base-five stacks. Finding a table that passes the check
remains open. The conclusion concerns the five-rule source.
-/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Direct
open HiddenTile.Ivy.Fifo (Word cursor takeOne table line)
set_option Elab.async false

variable {p : CTS.Program} (d : Plan p)

def tape (w : Word) := Energy.literal 3 (act d (cursor p 0) w []).ones

theorem installed (w : Word) : scan 0 (tape d w) = act d (cursor p 0) w [] :=
  Energy.install _ _

theorem present (c : Program) (b : Bool) (x y : Word) : (store c (b::x) y).ones ≠ [] := by
  have g : value (b::x)>0 := by
    rw [value]
    cases b <;> simp [Ages.digit]
  cases e : value (b::x) with
  | zero => omega
  | succ n =>
    rw [store,loaded,e]
    exact List.cons_ne_nil _ _

theorem empty {x y : Word} (i : Fin p.size) (h : Normal x y) :
    (readout d i x y).ones=[] ↔ x++y=[] := by
  cases x with
  | nil => rw [h rfl]; exact iff_of_true rfl rfl
  | cons b x =>
    rw [readout, if_neg (by simp)]
    exact iff_of_false (present (d.active i y.isEmpty) b x y) (by simp)

variable (h : Closed d)
include h

theorem settle (i : Fin p.size) (x y : Word) :
    ∃n u v, Normal u v ∧ x++y=u++v ∧ turns (act d i x y) n=readout d i u v := by
  cases x with
  | cons b x => exact ⟨0,b::x,y,by simp [Normal],rfl,by simp [readout,turns]⟩
  | nil =>
    by_cases e : y=[]
    · subst y
      exact ⟨span (rule (p.rules i)),[],[],by simp [Normal],rfl,halt d h i⟩
    refine ⟨span (rule (p.rules i))+(81*y.length+81),y,[],by simp [Normal],by simp,?_⟩
    rw [readout,if_neg e]
    exact transfer d h i y e

theorem stage (w : Word) (t : Nat) :
    ∃n x y, t≤n ∧ Normal x y ∧ line p w t=x++y ∧
      turns (scan 0 (tape d w)) n=readout d (cursor p t) x y := by
  induction t with
  | zero =>
    obtain ⟨n,x,y,a,b,c⟩ := settle d h (cursor p 0) w []
    rw [List.append_nil] at b
    exact ⟨n,x,y,Nat.zero_le _,a,b,by rw [installed,c]⟩
  | succ t ih =>
    obtain ⟨n,x,y,l,a,b,c⟩ := ih
    rw [HiddenTile.Ivy.Fifo.tick,b]
    cases x with
    | nil =>
      rw [a rfl]
      refine ⟨n+1,[],[],by omega,by simp [Normal],rfl,?_⟩
      rw [turns,c];rfl
    | cons bit x =>
      let i := cursor p t
      let r := rule (p.rules i)
      let y' := y++r bit
      obtain ⟨m,u,v,l',a',e⟩ := settle d h (advance p i) x y'
      refine ⟨n+span r+m,u,v,by unfold span; omega,l',?_,?_⟩
      · rw [←a',List.cons_append,takeOne]
        cases bit <;> simp [y',r,rule,table,i]
      rw [turns.add,turns.add,c,readout,if_neg (by simp),consume d h]
      rw [←next]
      exact e

theorem binary (w : Word) (t : Nat) :
    ∃n x y, t≤n ∧ Normal x y ∧ line p w t=x++y ∧
      Fifo.read (tape d w) (stamp (tape d w) n) = readout d (cursor p t) x y := by
  obtain ⟨n,x,y,r,a,b,c⟩ := stage d h w t
  exact ⟨n,x,y,r,a,b,by rw [Fifo.exact,c]⟩

theorem exhaustion (w : Word) :
    (∃t,line Bobbin.source (tape d w) t=[]) ↔ ∃t,line p w t=[] := by
  rw [Fifo.halt]
  constructor
  · rintro ⟨k,g⟩
    obtain ⟨n,x,y,r,a,b,c⟩ := stage d h w k
    have j := Sample.eventually g (n-k)
    rw [Nat.add_sub_of_le r,c,empty d _ a,←b] at j
    exact ⟨k,j⟩
  rintro ⟨k,g⟩
  obtain ⟨n,x,y,r,a,b,c⟩ := stage d h w k
  exact ⟨n,by rw [c,empty d _ a,←b,g]⟩

omit h in
theorem verified (ok : check d=true) (w : Word) :
    (∃t,line Bobbin.source (tape d w) t=[]) ↔ ∃t,line p w t=[] :=
  exhaustion d (of_decide_eq_true ok) w

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Direct
