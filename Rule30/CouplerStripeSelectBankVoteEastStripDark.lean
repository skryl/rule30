import Rule30.CouplerStripeSelectBankVoteEastStripBase

/-! If a periodic column ever goes high, it resets the
next site and the same period extends. A permanently dark column
forces a permanent high two sites farther east. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Strip
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)
attribute [local irreducible] Carrier.ray

def Dark (x : Row) (i : Int) (t : Nat) := ∀u : Nat,t≤u → ray x u i=false
def Light (x : Row) (i : Int) (t : Nat) := ∀u : Nat,t≤u → ray x u i=true

variable {x : Row} {i : Int} {t p m u : Nat}

theorem reset (h : Loop x i t p) (l : t≤u) (e : ray x u i=true) :
    Loop x (i+1) (u+1) p := by
  have f := following h l
  apply widen (shift f 1)
  rw [show u+1+p=u+p+1 by omega,Carrier.advance,Carrier.advance,Int.add_sub_cancel,
    f _ (by omega),f _ (Int.le_refl _),e]
  simp [Rule30.localRule]

theorem dark (h : Loop x i t p) (b : 0<p)
    (e : ¬∃u,t≤u ∧ u<t+p ∧ ray x u i=true) : Dark x i t := by
  intro u l
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases z : u<t+p
    · cases w : ray x u i with
      | false => rfl
      | true => exact False.elim (e ⟨u,l,z,w⟩)
    have f := following h (by omega : t≤u-p) i (Int.le_refl _)
    rw [Nat.sub_add_cancel (by omega)] at f
    exact f.trans (ih _ (by omega) (by omega))

theorem sticky (d : Dark x i t) (l : t≤u) (e : ray x u (i+2)=true) : Light x (i+2) u := by
  intro v r
  have atTime (n : Nat) : ray x (u+n) (i+2)=true := by
    induction n with
    | zero => exact e
    | succ n ih =>
      rw [←Nat.add_assoc,Carrier.advance,Int.add_sub_cancel,d _ (by omega),ih]
      simp [Rule30.localRule]
  rw [show v=u+(v-u) by omega]
  exact atTime _

theorem light (h : Flow.Edge x 0) (d : Dark x ↑m t) :
    Light x (↑m+2) (t+m+1) := by
  obtain ⟨u,l,v,w⟩ := two h m t
  have e := w.resolve_left (fun y => Bool.noConfusion ((d u l).symm.trans y))
  have f : ray x (u+1) (↑m+2)=true := by
    rw [Carrier.advance,Int.add_sub_cancel,show (↑m:Int)+2-1=↑m+1 by omega,d _ l,e]
    rfl
  exact fun s g => sticky d (by omega) f _ (by omega)

theorem extend (h : Loop x ↑m t p) (b : 0<p) (a : Flow.Edge x 0) :
    Loop x (↑m+1) (t+p) p ∨ Light x (↑m+2) (t+m+1) := by
  by_cases e : ∃u,t≤u ∧ u<t+p ∧ ray x u ↑m=true
  · obtain ⟨u,l,v,w⟩ := e
    exact Or.inl (following (reset h l w) (by omega))
  exact Or.inr (light a (dark h b e))

end Rule30.WriteChain.Select.Bank.Vote.East.Strip
