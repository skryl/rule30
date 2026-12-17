import Rule30.BobbinChorusRank

/-! A finite partition preserves unbounded simultaneous multiplicity on one fixed class. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Chorus
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)
open Crossing (pin due point physical)
open Echo (actual carrier site tick)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

variable {x y : Row} {w : Word} {i j k m n p r s t d : Nat}

def Rich (P : Nat → Nat → Prop) :=
  ∀ m,∃ i, m≤i ∧ ∃ l : List Nat, l.Nodup ∧ m≤l.length ∧ ∀ k∈l,P i k

variable {P Q : Nat → Nat → Prop}

theorem Rich.map (h : Rich P) (g : ∀ i k,P i k → Q i k) : Rich Q := by
  intro m
  obtain ⟨i,a,l,b,z,r⟩ := h m
  exact ⟨i,a,l,b,z,fun k t => g i k (r k t)⟩

theorem splitLength (l : List Nat) (f : Nat → Bool) :
    (l.filter f).length+(l.filter fun k => !f k).length=l.length := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    cases e : f k <;> simp [List.filter,e] <;> omega

theorem either (h : Rich (fun i k => P i k ∨ Q i k)) : Rich P ∨ Rich Q := by
  classical
  by_cases g : Rich P
  · exact Or.inl g
  right
  have e : ∃ m,¬∃ i, m≤i ∧ ∃ l : List Nat, l.Nodup ∧ m≤l.length ∧ ∀ k∈l,P i k := by
    apply Classical.byContradiction
    intro u
    exact g fun m => Classical.byContradiction (fun v => u ⟨m,v⟩)
  obtain ⟨p,u⟩ := e
  intro m
  obtain ⟨i,a,l,b,z,r⟩ := h (p+m)
  let f := fun k => decide (P i k)
  have t : ¬p≤(l.filter f).length := by
    intro v
    refine u ⟨i,by omega,_,List.filter_sublist.nodup b,v,fun k s => ?_⟩
    exact of_decide_eq_true (List.mem_filter.mp s).2
  have w := splitLength l f
  refine ⟨i,by omega,l.filter (fun k => !f k),List.filter_sublist.nodup b,by omega,fun k s => ?_⟩
  obtain ⟨v,y⟩ := List.mem_filter.mp s
  exact (r k v).resolve_left (by simpa [f] using y)

theorem select {z : Nat} {A : Nat → Nat → Fin z → Prop}
    (h : Rich (fun i k => ∃ c,A i k c)) : ∃ c,Rich (fun i k => A i k c) := by
  induction z with
  | zero =>
    obtain ⟨_,_,l,_,g,f⟩ := h 1
    obtain ⟨c,_⟩ := f (l[0]'g) (List.getElem_mem _)
    exact Fin.elim0 c
  | succ z ih =>
    simp only [Fin.exists_fin_succ] at h
    rcases either h with a|b
    · exact ⟨0,a⟩
    obtain ⟨c,e⟩ := ih (A:=fun i k c => A i k c.succ) b
    exact ⟨c.succ,e⟩

theorem scarce (q : Nat) : ¬Rich (fun _ k => k=q) := by
  intro h
  obtain ⟨_,_,l,g,f,u⟩ := h 2
  exact (List.pairwise_iff_getElem.mp g 0 1 (by omega) f (by decide))
    ((u _ (List.getElem_mem _)).trans (u _ (List.getElem_mem _)).symm)

end Rule30.ForwardLoom.Bobbin.Fifo.Chorus
