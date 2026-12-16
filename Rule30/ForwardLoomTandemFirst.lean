import Rule30.ForwardLoomTandemPath

/-! The first packet and the site-2 intervention. The intervening
storage step clears the low ten sites and the whole western half. -/
namespace Rule30.ForwardLoom.Tandem
open Seam Watched.Control
open Recall (Travel)

theorem natural (b c : Bool) (w : Word) : Travel (input b c w) 405 (rowA (trial b c) w) := by
  have g : older (trial b c)=offer b c := by
    rw [older,show (trial b c).leftIn=b by cases b <;> cases c <;> rfl,
      show (trial b c).rightIn=c by cases b <;> cases c <;> rfl,
      show (trial b c).early=false by cases b <;> cases c <;> rfl]
    rfl
  rw [rowA,g]
  exact contact b c w

theorem emitted (b c : Bool) (w : Word) :
    Travel (input b c w) 406 (receipt (trial b c) w) :=
  (natural b c w).join (give _ _)

theorem stored (b c : Bool) (w : Word) :
    Travel (input b c w) 454 (held (trial b c) w) :=
  (emitted b c w).join (save _ _)

theorem incomingB (b c : Bool) (w : Word) :
    Travel (input b c w) 525 (rowB (trial b c) w) := by
  have g := (natural b c w).join (read (trial b c) w)
  cases b <;> cases c <;> exact g

theorem combined (b c : Bool) (w : Word) :
    Travel (input b c w) 526 (result (trial b c) w) :=
  (incomingB b c w).join (respond _ _)

theorem edit (b : Bool) (w : Word) :
    Recall.reverseAt (run (input b true w) 405) 1=rowA (revised b) w := by
  rw [(contact _ _ _).eq,Recall.change]
  rw [rowA,older,show (revised b).leftIn=b by cases b <;> rfl,
    show (revised b).rightIn=true by cases b <;> rfl,
    show (revised b).early=true by cases b <;> rfl,if_pos rfl]

theorem triggered (b : Bool) (w : Word) :
    Travel (rowA (revised b) w) 120 (rowB (revised b) w) := by
  have g : inputs (revised b)=join (revised b) := by
    rw [inputs,if_neg (by cases b <;> decide),if_neg (by cases b <;> decide)]
  rw [rowB,g]
  exact read (revised b) w

theorem cleared (w : Word) (s t : Trial) : LeftOf (held s w) (held t w) 10 := by
  have h (a : Trial) : away a%1024=610 := by
    have p := (parked a).2.2.2
    split at p <;> omega
  have g : away s%2^10=away t%2^10 := (h s).trans (h t).symm
  intro i l
  rw [held,held]
  by_cases e : i≤0
  · rw [build,build,if_pos e,if_pos e]
  obtain ⟨j,rfl⟩ : ∃j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [right,right]
  exact ((Watched.Match.same g) j (by omega)).trans
    (Watched.initial _ _ j (by omega)).symm

end Rule30.ForwardLoom.Tandem
