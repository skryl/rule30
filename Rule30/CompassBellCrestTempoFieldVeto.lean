import Rule30.CompassBellCrestTempoFieldAdvance

/-! In every four rounds, an actual data read is suppressed by
a one-site change of the preceding generated pulse. -/
namespace Rule30.HiddenTile.Difference.Pivot.Tempo.Field

def enabled (x : Row) (j : Int) :=
  let y := Five.Stock.flip x (j+1)
  (uses x j 2 ∧ ¬uses y j 2) ∨ (uses x j 3 ∧ ¬uses y j 3) ∨ (uses x j 4 ∧ ¬uses y j 4)

def level (v : Nat) :=
  if (0x14141114141411141414111410141114:Nat).testBit v then
    if (0x400000000000000040000:Nat).testBit v then 1
    else if (0x4000004040400040404000000040004:Nat).testBit v then 2 else 3
  else 0

theorem checkedEnabled (a b c d e f : Bool) :
    ((bTest a b c d e f ∧ ¬bTest (!a) b c d e f) ∨
      (cTest a b c d e f ∧ ¬cTest (!a) b c d e f) ∨
      (dTest a b c d e f ∧ ¬dTest (!a) b c d e f)) ↔ level (assembled a b c d e f)=0 := by
  unfold bTest cTest dTest
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide +kernel

set_option maxHeartbeats 48000000 in
theorem descent : ∀i : Fin 128,level i.val≠0 →
    ∀k : Fin 128,level (output i.val k.val)<level i.val := by decide +kernel

variable {x : Row} {j : Int}

theorem Run.enabled (p : Run x j) : Field.enabled x j ↔ level (Field.address x j)=0 := by
  dsimp only [Field.enabled]
  rw [p.uses 2 (by decide),p.uses 3 (by decide),p.uses 4 (by decide),
    p.edit.uses 2 (by decide),p.edit.uses 3 (by decide),p.edit.uses 4 (by decide)]
  simp only [write,Five.Stock.flip,Int.add_right_inj,↓reduceIte]
  exact checkedEnabled _ _ _ _ _ _

theorem Run.decrease (p : Run x j) (n : ¬Field.enabled x j) :
    level (Field.address (run x 8) (j-1))<level (Field.address x j) := by
  obtain ⟨k,l,u⟩ := p.update
  obtain ⟨v,r,w⟩ := Restart.packed x j 7
  rw [p.enabled,p.address w r] at n
  rw [u,p.address w r]
  exact descent ⟨v,r⟩ n ⟨k,l⟩

theorem bound (v : Nat) : level v≤3 := by unfold level;repeat' first | split | decide

theorem active (w : Restart.Bits) (n : Nat) :
    ∃k,n≤k ∧ k≤n+3 ∧ enabled (stage w k) (site k) := by
  let a := fun k => level (address (stage w k) (site k))
  have f (k : Nat) (p : ¬enabled (stage w k) (site k)) : a (k+1)<a k := by
    unfold a
    rw [show stage w (k+1)=run (stage w k) 8 by rw [stage,stage,Nat.mul_succ,run_add],
      show site (k+1)=site k-1 by unfold site;omega]
    exact (prepared w k).1.decrease p
  apply Classical.byContradiction
  intro r
  have h (k : Nat) (l : n≤k) (u : k≤n+3) := f k (fun e => r ⟨k,l,u,e⟩)
  have h0 := h n (by omega) (by omega)
  have h1 := h (n+1) (by omega) (by omega)
  have h2 := h (n+2) (by omega) (by omega)
  have h3 := h (n+3) (by omega) (by omega)
  change a (n+2)<a (n+1) at h1
  change a (n+3)<a (n+2) at h2
  have b : a n≤3 := bound _
  omega

theorem veto (w : Restart.Bits) (n : Nat) :
    ∃k,n≤k ∧ k≤n+3 ∧
      let j := site k
      let y := stage w (k+1)
      let z := step (Five.Stock.flip (run (code.row w) (8*(k+1)+7)) (j-1))
      ∃i : Int,2≤i ∧ i≤4 ∧ y (j-1+i)=z (j-1+i) ∧
        uses y (j-1) i ∧ ¬uses z (j-1) i := by
  obtain ⟨m,l,u,g⟩ := active w (n+1)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m≠0 by omega)
  refine ⟨k,by omega,by omega,?_⟩
  dsimp only
  rw [(feedback w k).1]
  rw [show site (k+1)=site k-1 by unfold site;omega,enabled,Int.sub_add_cancel] at g
  rcases g with a|b|c
  · exact ⟨2,by decide,by decide,by rw [Five.Stock.flip,if_neg (by omega)],a⟩
  · exact ⟨3,by decide,by decide,by rw [Five.Stock.flip,if_neg (by omega)],b⟩
  exact ⟨4,by decide,by decide,by rw [Five.Stock.flip,if_neg (by omega)],c⟩

end Rule30.HiddenTile.Difference.Pivot.Tempo.Field
