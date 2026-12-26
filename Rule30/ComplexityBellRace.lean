import Rule30.ComplexityBellContact

/-!
A fixed, local first-report decision. The two reports occupy the
same sixteen sites and differ at their western end. There is no
query time or variable location in the definition of Wins. A report
can be followed by other reports, which this observer ignores.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime.Rotor.Bell
open Rule30.Selector.Weighted.Receiver.Live (bell)
set_option Elab.async false
set_option maxHeartbeats 2500000
attribute [local irreducible] Rule30.run

def token (b : Bool) : Detector := ⟨-10985,b::bell.pattern,by simp⟩

theorem fires (b : Bool) (x : Row) :
    (token b).fires x ↔ x (-10985)=b ∧ bell.fires x := by
  constructor
  · intro h
    refine ⟨h ⟨0,by simp [token]⟩,?_⟩
    intro i
    have a := h i.succ
    change x (-10985+↑(i.val+1))=bell.pattern.get i at a
    rw [show (-10985:Int)+↑(i.val+1)= -10984+↑i.val by omega] at a
    exact a
  rintro ⟨a,h⟩
  change ∀i : Fin (bell.pattern.length+1), x (-10985+↑i.val)=(b::bell.pattern).get i
  intro i
  cases i using Fin.cases with
  | zero => exact a
  | succ i =>
    change x (-10985+↑(i.val+1))=bell.pattern.get i
    rw [show (-10985:Int)+↑(i.val+1)= -10984+↑i.val by omega]
    exact h i

def First (x : Row) (b : Bool) (t : Nat) :=
  (token b).fires (run x t) ∧ ∀j<t, ∀c : Bool, ¬(token c).fires (run x j)

def Wins (x : Row) := ∃t, First x false t

theorem exactFirst (v : List Bool) (z b : Bool) (t : Nat) :
    First (row v z) b t ↔ t=Program.clock v ∧ b=(z && Program.bit v) := by
  have a := (report v z _ (Nat.le_refl _)).mpr rfl
  constructor
  · rintro ⟨e,h⟩
    have l : t≤Program.clock v := by
      apply Nat.le_of_not_gt
      exact fun u => h _ u _ ((fires _ _).mpr ⟨rfl,a⟩)
    obtain ⟨w,r⟩ := (fires _ _).mp e
    have g := (report v z t l).mp r
    rw [g,delivered] at w
    exact ⟨g,w.symm⟩
  rintro ⟨rfl,rfl⟩
  refine ⟨(fires _ _).mpr ⟨delivered v z,a⟩,?_⟩
  intro j l c e
  exact Nat.ne_of_lt l ((report v z j (Nat.le_of_lt l)).mp ((fires _ _).mp e).2)

theorem win (v : List Bool) : Wins (row v true) ↔ Program.bit v=false := by
  simp only [Wins,exactFirst,Bool.true_and,exists_eq_left,eq_comm (a:=false)]

/-- The very next Rule 30 update carries the decision at the first bell site. -/
theorem response (v : List Bool) (z : Bool) :
    run (row v z) (Program.clock v+1) (-10984)=(!(z && Program.bit v)) := by
  have a := (report v z _ (Nat.le_refl _)).mpr rfl
  have l : run (row v z) (Program.clock v) (-10984)=false := a ⟨0,by decide⟩
  have r : run (row v z) (Program.clock v) (-10983)=true := a ⟨1,by decide⟩
  rw [Rule30.run,Rule30.step,localRule]
  change (run _ _ (-10985) ^^ (run _ _ (-10984) || run _ _ (-10983)))=_
  rw [delivered,l,r]
  cases z <;> cases Program.bit v <;> rfl

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime.Rotor.Bell
