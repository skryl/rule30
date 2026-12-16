import Rule30.QuickLibrarySteerPicketRimReach

namespace Rule30.Quick.Seven.Library.Steer.Picket.Cutoff
open Vault Rim Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 12000

/-! A linearly growing deadline for every possible first report.
Only the position of the first departure from the background is
needed. This does not require blank input or a bound on suffix size. -/

def horizon (w : Nat) := 134^29 + 17955*w
def levels (length : Nat) := (length-3)/7

variable {x : Row} {i : Int} {n : Nat}

theorem aligned (f : Front x 0 i) : Prefix x i := by
  intro j l
  have e := f.1 j l
  rw [background] at e
  exact e

theorem different (f : Front x 0 i) : x i≠stock i := by
  have e := f.2
  rw [background] at e
  exact e

theorem nearby (f : Front x 0 i) (h : Head x) (a : trip x n)
    (u : i<9) : n<134^29 := by
  have l : 2≤i := by
    by_cases q : 2≤i
    · exact q
    exact False.elim (different f (h i (by omega)))
  have tab : ∀j : Fin 7,
      (j.val:Int)+2+cap (profile 0 (j.val+2))<span 29 := by decide +kernel
  have q := tab ⟨(i-2).toNat,by omega⟩
  dsimp only at q
  rw [show ((i-2).toNat:Int)+2=i by omega] at q
  exact f.deadline h a 29 q

theorem firstBound (w : Nat) (h : Head x) (f : Front x 0 i) (a : trip x n)
    (l : i<7*w+9) : n<horizon w := by
  induction w generalizing x i n with
  | zero => exact nearby f h a (by omega)
  | succ w ih =>
    by_cases d : i<9
    · have b := nearby f h a d
      unfold horizon;omega
    have p : Prefix x 9 := fun j e => aligned f j (by omega)
    obtain ⟨m,b,_,u⟩ := gap p a
    have q : Prefix (up x) (i-7) := by
      rw [lift,Int.sub_add_cancel]
      exact aligned f
    have r : up x (i-7)≠stock (i-7) := by
      rw [up,Int.sub_add_cancel]
      intro g
      exact different f (g.trans (space 0 _ _ (by omega)))
    have e := ih (above p) (Front.zero q r) b (by omega)
    unfold horizon at e ⊢
    omega

theorem stockQuiet (n : Nat) : run stock (4*n) 2=true := by
  have h : run stock (4*n)=stock := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.mul_succ,run_add,ih,cycle]
  rw [h];rfl

theorem observed (h : Head x) (a : trip x n) {width : Nat}
    (p : ∃j<(width:Int), x j≠stock j) : n<horizon (levels width) := by
  obtain ⟨j,l,r⟩ := p
  rcases stock_or_front h with d|⟨i,f⟩
  · exact False.elim (r (congrFun d j))
  have u : i≤j := by
    by_cases z : i≤j
    · exact z
    exact False.elim (r (aligned f j (by omega)))
  exact firstBound _ h f a (by unfold levels;omega)

end Rule30.Quick.Seven.Library.Steer.Picket.Cutoff
