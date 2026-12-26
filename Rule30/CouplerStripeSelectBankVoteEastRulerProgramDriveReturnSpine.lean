import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnLocate

/-! After changing a marker, the original scan fixture need no
longer be present. The rightmost disagreement with the initial
row at each dyadic time still exists, is computable, and moves
strictly west. This statement applies even with other edits
farther west. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Spine
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
open Switch.Register (right Shared Cycle)
attribute [local irreducible] cell Switch.Register.right


def point (t : Nat) (o : Int) : Bridge.Point :=
  ⟨t,((-o).toNat+1)/2,decide ((-o).toNat%2=1)⟩

def levels (x : Row) (j : Nat) (m : Int) (s k : Nat) :=
  let t := pulse s k
  point t (locate x j (m-2*↑t) t)

structure Field (x : Row) (s : Nat) (q : Nat → Bridge.Point) : Prop where
  clock : Clock x s
  time : ∀k, (q k).tick=pulse s k
  mark : ∀k, Mark x (pulse s k) (Bridge.marker (q k))

variable {x y : Row} {j s k t : Nat} {m i o : Int} {q r : Nat → Bridge.Point}

theorem marker (t : Nat) (l : o≤0) : Bridge.marker (point t o)=o := by
  simp only [Bridge.marker,point,Depth.spot]
  by_cases e : (-o).toNat%2=1
  · rw [decide_eq_true e]
    simp only [Bool.toNat_true]
    omega
  rw [decide_eq_false e]
  simp only [Bool.toNat_false]
  omega

theorem Mark.west (a : Mark x t o) (b : Cycle x i t) : o<i := by
  by_cases e : o<i
  · exact e
  have z := a.diff
  rw [b _ (by omega)] at z
  exact False.elim ((show ∀d : Bool,d=(!d) → False by decide) _ z)

theorem Mark.inherit (h : Mark x t o) (w : Shared (o+1) y x) : Mark y t o := by
  constructor
  · intro i l
    rw [w.after t _ l,h.same _ l,w _ l]
  have e := Switch.Register.flip w t
  rw [h.diff] at e
  exact (show ∀a b c : Bool,(a ^^ !b)=(c ^^ b) → a=(!c) by decide) _ _ _ e

theorem existsField (h : emptyEast x j) (e : Flow.Edge x m) (a : Clock x s) :
    Field x s (levels x j m s) := by
  refine ⟨a,fun _ => rfl,?_⟩
  intro k
  have v := atTime a k
  have p := found h (complete h e v.1 (Int.le_refl _))
  have z := p.west v.2.2
  rw [levels,marker _ (by omega)]
  exact p

theorem initial (h : Seed x j) (a : Ranks x s q) : Field x s q :=
  ⟨a.clock,a.time,reference h a⟩

theorem Field.deep (a : Field x s q) (k : Nat) :
    Bridge.marker (q k)< -14-↑k :=
  (a.mark k).west (a.clock.2.2.extend k)

theorem Field.nearer (a : Field x s q) {d : Nat} (l : k<d) :
    Bridge.marker (q d)<Bridge.marker (q k) := by
  induction d with
  | zero => omega
  | succ d ih =>
    have b : Cycle x (Bridge.marker (q d)) (pulse s (d+1)) := by
      rw [twice,←Nat.mul_two]
      exact (a.mark d).same.double
    have f := (a.mark (d+1)).west b
    by_cases v : k=d
    · rwa [v]
    exact Int.lt_trans f (ih (by omega))

theorem Field.prefix (a : Field x s q) (b : Field y s r)
    (w : Shared (Bridge.marker (q k)+1) y x) {d : Nat} (l : d≤k) :
    Bridge.marker (r d)=Bridge.marker (q d) := by
  apply (b.mark d).unique
  apply (a.mark d).inherit
  intro i z
  rcases Nat.eq_or_lt_of_le l with p|p
  · subst d;exact w _ z
  have := a.nearer p
  exact w _ (by omega)

theorem Field.stableClock (a : Field x s q)
    (w : Shared (Bridge.marker (q k)+1) y x) : Clock y s := by
  refine ⟨a.clock.1,a.clock.2.1,?_⟩
  have z := a.deep k
  intro i l
  rw [w.after s _ (by omega),a.clock.2.2 _ l,w _ (by omega)]

theorem Field.continue (a : Field x s q)
    (w : Shared (Bridge.marker (q k)+1) y x) (h : emptyEast y j) (e : Flow.Edge y m) :
    Field y s (levels y j m s) ∧
      ∀d,d≤k → Bridge.marker (levels y j m s d)=Bridge.marker (q d) := by
  have b := existsField h e (a.stableClock w)
  exact ⟨b,fun _ l => a.prefix b w l⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Spine
