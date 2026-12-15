import Rule30.HiddenTileIvyBudBlock

/-! The two genuine generated symbols have distinct roles.
At most the first is deleted. A second reaches the marked
phase, and every later productive cycle returns there. -/
namespace Rule30.HiddenTile.Ivy.Bud.Block
open Fifo (Word line config)
open Willow (Slot)

variable {n k t u : Nat} {a b : Bool}

theorem during (a b : Bool) (l : u<4*n) :
    (queue n a b (2+u)).head?=some false := by
  rw [strip a b (by omega),zeros,show 4*n-u=4*n-u-1+1 by omega,
    List.replicate_succ,List.cons_append]
  rfl

theorem miss (a b : Bool) (l : k<n) :
    (config source (word n a b) (4*k+3)).phase=target.mark ∧
    (queue n a b (4*k+3)).head?=some false ∧ ¬marked n a b (4*k+3) := by
  have e : (queue n a b (4*k+3)).head?=some false := by
    rw [show 4*k+3=2+(4*k+1) by omega]
    exact during _ _ (by omega)
  have z : line source (word n a b) (4*k+3)≠[] := by
    change queue n a b (4*k+3)≠[]
    intro h;rw [h] at e;contradiction
  rw [marked.active,e,Fifo.phase z,Fin.ext_iff]
  refine ⟨?_,rfl,by simp⟩
  change (4*k+3)%4=3
  omega

theorem arrivesAgain (n : Nat) (a b : Bool) (k : Nat) :
    queue n a b (4*n+(4*k+3))=(if a && b then [true] else []) := by
  cases k with
  | zero => exact arrives _ _ _
  | succ k =>
    cases e : a && b with
    | false =>
      have z := returning n a b k
      rw [e] at z
      exact Fifo.line.done (p:=source) (w:=word n a b) (k:=4*n+4*(k+1)) z (by omega)
    | true =>
      rw [delayed _ _ _ (by omega)]
      have z := lineAt a b (k+1)
      rw [turnWord,if_neg (Nat.succ_ne_zero _),product,Willow.pair.left,Willow.pair.right,e] at z
      exact (branch true true z).2.2.1

theorem marks (n : Nat) (a b : Bool) (t : Nat) :
    marked n a b t ↔ (a && b)=true ∧ 4*n+3≤t ∧ t%4=3 := by
  rw [marked.active]
  by_cases e : t%4=3
  · by_cases l : 4*n+3≤t
    · obtain ⟨k,z⟩ : ∃k,t=4*n+(4*k+3) := ⟨t/4-n,by omega⟩
      rw [and_iff_right e,and_iff_left (And.intro l e),z,arrivesAgain]
      cases a && b <;> decide
    have z : t=2+(t-2) := by omega
    have m : (queue n a b t).head?=some false := by
      rw [z]
      exact during _ _ (by omega)
    rw [m]
    simp [l]
  simp [e]

theorem targetEvent (n : Nat) (a b : Bool) :
    Halts CTS.next target.marked (CTS.initial source (word n a b)) ↔ (a && b)=true := by
  constructor
  · rintro ⟨t,e⟩
    exact ((marks n a b t).mp e).1
  intro e
  exact ⟨4*n+3,(marks n a b _).mpr ⟨e,by omega,by omega⟩⟩

theorem pendingPair (e : (a || b)=true) :
    queue n a b (4*n+2)=pending 0 (a && b) := by
  rw [Nat.add_comm,strip a b (Nat.le_refl _),Nat.sub_self]
  cases a <;> cases b <;> first | rfl | contradiction

end Rule30.HiddenTile.Ivy.Bud.Block
