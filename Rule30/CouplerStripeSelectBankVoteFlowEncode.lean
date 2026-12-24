import Rule30.CouplerStripeSelectBankVoteFlowProgram

/-! The finite timing-word compiler only changes the next
unused initial bit. The resulting branch word recovers the entire
initial block when the strict east side is known. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Flow
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (Shared)

def encode (x : Row) (j i : Int) (t : Nat) (w : Nat → Bool) : Nat → Row
  | 0 => x
  | n+1 =>
    let y := encode x j i t w n
    if (pause y j i t (n+1)=0 ↔ w n=true) then y else change y (site i n)

variable {x y : Row} {j i : Int} {t n : Nat}

theorem compiled (h : Beacon x j) (l : i+1<j) (t n : Nat) (w : Nat → Bool) :
    Patch (encode x j i t w n) x i n ∧ Fits (encode x j i t w n) j i t n w := by
  induction n with
  | zero => exact ⟨fun _ _ => rfl,fun _ u => False.elim (by omega)⟩
  | succ n ih =>
    let y := encode x j i t w n
    have u := inherits h (outside ih.1) (by omega)
    obtain ⟨z,q,f⟩ := extend u l ih.2
    have a := f n (by omega)
    have b : encode x j i t w (n+1)=z := by
      rw [encode]
      rcases q with eq|eq
      · rw [eq] at a ⊢
        exact if_pos a
      rw [eq] at a ⊢
      rw [opposite u l (eastern y (site i n)) (oppositeAt y (site i n))] at a
      apply if_neg
      intro g
      exact (show ∀A B : Prop,(¬A ↔ B) → (A ↔ B) → False from
        fun _ _ v s => (fun r => r (s.mpr (v.mp r))) (fun c => (v.mpr (s.mp c)) c)) _ _ a g
    rw [b]
    refine ⟨?_,f⟩
    rcases q with rfl|rfl
    · exact grow ih.1
    exact switch ih.1

theorem recover (h : Beacon x j) (l : i+1<j) (e : Shared (i+1) y x)
    (t n : Nat) (u : ∀v : Nat,v<n →
      (pause y j i t (v+1)=0 ↔ pause x j i t (v+1)=0)) :
    Shared (site i n+1) y x := by
  induction n with
  | zero => simpa [site] using e
  | succ n ih =>
    have s := ih (fun v r => u v (by omega))
    intro m r
    rw [nextSite,Int.sub_add_cancel] at r
    by_cases z : site i n+1≤m
    · exact s m z
    rw [show m=site i n by omega]
    by_cases g : y (site i n)=x (site i n)
    · exact g
    have f : y (site i n)=(!x (site i n)) := (show ∀a b : Bool,a≠b → a=(!b) by decide) _ _ g
    have a := (u n (by omega)).symm.trans (opposite h l s f t)
    exact False.elim ((fun c => c (a.mpr c)) (fun b => a.mp b b))

end Rule30.WriteChain.Select.Bank.Vote.Flow
