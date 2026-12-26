import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineFrame

/-! When two successive markers are one or two sites apart,
every edit at and below the first leaves the second location
unchanged. The second case uses the even base period and
the complementary half-waves at the first marker. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Spine
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
open Switch.Register (right Shared Cycle)
attribute [local irreducible] cell Switch.Register.right


variable {x y : Row} {o : Int} {t s k : Nat} {q r : Nat → Bridge.Point}

theorem Mark.phase (h : Mark x t o) (u : Nat) : Mark (right x u) t o := by
  have e : right (right x u) t=right x (t+u) := by
    rw [Nat.add_comm,Switch.Register.add]
  have z := Switch.Register.flip h.same u
  rw [h.diff,←Switch.Register.add] at z
  constructor
  · intro i l
    rw [e,h.same.later u _ l]
  rw [e]
  exact (show ∀a b c : Bool,(a ^^ b)=(!c ^^ c) → a=(!b) by decide) _ _ _ z

theorem Mark.half (h : Mark x t o) (u : Nat) :
    right x (t+u) o=(!right x u o) := by
  rw [Nat.add_comm,Switch.Register.add,(h.phase u).diff]

private theorem evenZero {v : Nat → Bool} {b : Bool} (p : ∀n,v (n+1)=(v n ^^ b))
    (l : 2 ∣ t) : v t=v 0 := by
  obtain ⟨u,rfl⟩ := l
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [Nat.mul_succ,show 2*u+2=2*u+1+1 by omega,p,p,ih]
    exact (show ∀a c : Bool,((a ^^ c) ^^ c)=a by decide) _ _

private theorem periodTwo {v a : Nat → Bool} {b : Bool}
    (p : ∀n,v (n+1)=(v n ^^ (b && !a n))) (q : ∀n,a (t+n)=(!a n)) (l : 2 ∣ t) :
    v (t+t)=v 0 := by
  let d := fun n => v (t+n) ^^ v n
  have z (n : Nat) : d (n+1)=(d n ^^ b) := by
    unfold d
    rw [←Nat.add_assoc,p,p,q]
    exact (show ∀r s f b : Bool,((r ^^ (b && !!f)) ^^ (s ^^ (b && !f)))=
      ((r ^^ s) ^^ b) by decide) _ _ _ _
  have e := evenZero z l
  unfold d at e
  rw [Nat.add_zero] at e
  exact (show ∀a b c : Bool,(a ^^ b)=(b ^^ c) → a=c by decide) _ _ _ e

theorem Mark.twoBelow (a : Mark x t o) (b : Mark x (t+t) (o-2))
    (e : 2 ∣ t) (w : Shared o y x) : Mark y (t+t) (o-2) := by
  have u (n : Nat) : (right y n (o-1) ^^ right x n (o-1))=(y (o-1) ^^ x (o-1)) :=
    Switch.Register.flip (i:=o-1) (by rwa [Int.sub_add_cancel]) n
  let v := fun n => right y n (o-2) ^^ right x n (o-2)
  have z (n : Nat) : v (n+1)=(v n ^^ ((y (o-1) ^^ x (o-1)) && !right x n o)) := by
    unfold v
    rw [Switch.Register.advance,Switch.Register.advance,Int.sub_add_cancel,
      show o-2+1=o-1 by omega,w.after n o (Int.le_refl _),←u n]
    exact (show ∀i j s q r : Bool,
      ((i ^^ (s || r)) ^^ (j ^^ (q || r)))=((i ^^ j) ^^ ((s ^^ q) && !r))
      by decide) _ _ _ _ _
  have f := periodTwo (a:=fun n => right x n o) z a.half e
  unfold v at f
  rw [Switch.Register.start,Switch.Register.start,b.diff] at f
  constructor
  · intro i l
    by_cases g : o≤i
    · rw [w.after _ _ g,b.same i l,w _ g]
    rw [show i=o-1 by omega]
    have d := u (t+t)
    rw [b.same _ (by omega)] at d
    exact (show ∀r s q : Bool,(r ^^ q)=(s ^^ q) → r=s by decide) _ _ _ d
  exact (show ∀r s q : Bool,(r ^^ !q)=(s ^^ q) → r=(!s) by decide) _ _ _ f

theorem Mark.shortGap {i : Int} (a : Mark x t o) (b : Mark x (t+t) i)
    (e : 2 ∣ t) (l : o-2≤i) (w : Shared (o+1) y x) : Mark y (t+t) i := by
  by_cases g : o-1≤i
  · by_cases v : o≤i
    · exact b.inherit (fun z u => w z (by omega))
    rw [show i=o-1 by omega] at b ⊢
    by_cases h : y o=x o
    · apply b.inherit
      intro z u
      by_cases d : z=o
      · rwa [d]
      exact w _ (by omega)
    apply (b.phase t).inherit
    intro z u
    by_cases d : z=o
    · rw [d,a.diff]
      exact (show ∀p q : Bool,p≠q → p=(!q) by decide) _ _ h
    rw [a.same _ (by omega)]
    exact w _ (by omega)
  rw [show i=o-2 by omega] at b ⊢
  by_cases h : y o=x o
  · apply a.twoBelow b e
    intro z u
    by_cases d : z=o
    · rwa [d]
    exact w _ (by omega)
  apply (a.phase t).twoBelow (b.phase t) e
  intro z u
  by_cases d : z=o
  · rw [d,a.diff]
    exact (show ∀p q : Bool,p≠q → p=(!q) by decide) _ _ h
  rw [a.same _ (by omega)]
  exact w _ (by omega)

theorem Field.stable (a : Field x s q) (b : Field y s r)
    (l : Bridge.marker (q k)-2≤Bridge.marker (q (k+1)))
    (w : Shared (Bridge.marker (q k)+1) y x) :
    Bridge.marker (r (k+1))=Bridge.marker (q (k+1)) := by
  have h := a.mark (k+1)
  have g := b.mark (k+1)
  rw [twice] at h g
  have e := (atTime a.clock k).2.1
  exact g.unique ((a.mark k).shortGap h (by omega) l w)

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Spine
