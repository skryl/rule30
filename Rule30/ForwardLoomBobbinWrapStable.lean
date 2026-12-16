import Rule30.ForwardLoomBobbinWrapCheck
import Rule30.ForwardLoomBobbinSealJudge

/-! A word over a closed nonerasing alphabet cannot lose its last
letter, and even a single pop preserves the vector of phases. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Wrap
open Action (act below)
open Clone (Node)
set_option Elab.async false

def Stable (v : Node) :=
  ∃ a : Tape, Seal.wall v.1 a=true ∧ v.2.all (fun r=>a.contains r)=true

def Safe (v : Node) :=
  ∀ n : Nat, fresh (Clone.run v n)=true

def Clear (v : Node) := v.1=four → (send 4 v.2).write≠4

def Away (v : Node) := ∀ n : Nat, Clear (Clone.run v n)

def Guard (v : Node) := Safe v ∧ Away v

variable {v : Node}

theorem stable_nil (q : Tape) : Stable (q,[]) := ⟨[],rfl,rfl⟩

theorem stable_of_frozen (h : frozen v=true) : Stable v := by
  rw [frozen,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true] at h
  rcases h with b|b
  · rcases v with ⟨q,w⟩
    change w=[] at b
    rw [b];exact stable_nil _
  have a := b.1
  rw [Seal.inside,Bool.and_eq_true] at a
  exact ⟨_,b.2,a.2⟩

theorem Stable.next (h : Stable v) :
    (Clone.step v).1=v.1 ∧ Stable (Clone.step v) := by
  rcases v with ⟨s,_|⟨r,w⟩⟩
  · exact ⟨rfl,h⟩
  obtain ⟨a,c,b⟩ := h
  change (r::w).all (fun d=>a.contains d)=true at b
  rw [List.all_cons,Bool.and_eq_true,List.contains_iff_mem] at b
  have f := List.all_eq_true.mp c r b.1
  simp only [Clone.arc_eq,Bool.and_eq_true,beq_iff_eq,Seal.inside] at f
  change act [r] s=s ∧ _ at f
  rw [Clone.step_eq,f.1]
  refine ⟨rfl,a,c,?_⟩
  change (w++below [r] s).all (fun d=>a.contains d)=true
  rw [List.all_append,Bool.and_eq_true]
  exact ⟨b.2,f.2.2⟩

theorem Stable.run (h : Stable v) (n : Nat) :
    (Clone.run v n).1=v.1 ∧ Stable (Clone.run v n) := by
  induction n with
  | zero => exact ⟨rfl,h⟩
  | succ n ih => exact ⟨ih.2.next.1.trans ih.1,ih.2.next.2⟩

theorem Stable.fresh (h : Stable v) : fresh v=true := by
  obtain ⟨a,c,b⟩ := h
  rw [Wrap.fresh,Bool.or_eq_true,beq_iff_eq,bne_iff_ne]
  by_cases k : v.2=[]
  · exact Or.inl k
  have i : Seal.inside a v.2=true := by
    rw [Seal.inside,Bool.and_eq_true,bne_iff_ne]
    exact ⟨k,b⟩
  have f := (Seal.inside.more c i).2
  rw [Seal.inside,Bool.and_eq_true,bne_iff_ne] at f
  right
  rw [Clone.advance,Clone.arc_eq]
  exact fun e => f.1 (congrArg Prod.snd e)

theorem Stable.guard (h : Stable v) (k : v.1≠four) : Guard v := by
  exact ⟨fun j=>(h.run j).2.fresh,
    fun n e=>False.elim (k ((h.run n).1.symm.trans e))⟩

theorem Safe.more (h : Safe v) : Safe (Clone.step v) := by
  intro i
  rw [show Clone.step v=Clone.run v 1 from rfl,←Clone.run_add]
  exact h _

theorem Away.more (h : Away v) : Away (Clone.step v) := by
  intro i
  rw [show Clone.step v=Clone.run v 1 from rfl,←Clone.run_add]
  exact h _

end Rule30.ForwardLoom.Bobbin.Fifo.Wrap
