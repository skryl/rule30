import Rule30.GridFeedbackLayout

/-!
Choose any function of the first three raw inputs. The same site
performs a product at tick 73 and folds that result into the
chosen function at 75. Each generated value also controls the
routing of the next input. All times and sites are fixed.
-/
namespace Rule30.Grid.Feedback.Chain
open Logic (Ternary Triple twoLink)
open Wire (Digits)

def data (x y z r v : Bool) : Five :=
  ⟨x.toNat+2*y.toNat+4*z.toNat+8*r.toNat+16*v.toNat,
    by cases x <;> cases y <;> cases z <;> cases r <;> cases v <;> decide⟩

def lookup (f : Bool → Bool → Bool → Bool) (s : Triple) :=
  f (s.val.testBit 0) (s.val.testBit 1) (s.val.testBit 2)

def code (f : Bool → Bool → Bool → Bool) : Ternary := Logic.truthIndex (lookup f)

theorem bits : ∀ x y z r v : Bool,
    let h := data x y z r v
    let i := (triple h).val
    bit h 0=x ∧ bit h 1=y ∧ firstValue h=(z ^^ (x && y)) ∧ bit h 3=r ∧ bit h 4=v ∧
      i.testBit 0=x ∧ i.testBit 1=y ∧ i.testBit 2=z := by decide

theorem output (f : Bool → Bool → Bool → Bool) (x y z r v : Bool) :
    lastValue (code f) (data x y z r v)=(f x y z ^^ ((z ^^ (x && y)) && r) ^^ v) := by
  obtain ⟨_,_,a,b,c,d,e,t⟩ := bits x y z r v
  rw [lastValue,a,b,c,show Logic.ternary (code f) (triple (data x y z r v))=
    lookup f (triple (data x y z r v)) from Logic.packed _ _,lookup,d,e,t]

theorem compile (f : Bool → Bool → Bool → Bool) :
    ∃ g : Ternary,∀ x y z r v : Bool,∀ w : Digits,
      let h := data x y z r v
      let input := row g h w
      let a := run input 71
      let b := run input 73
      let c := run input 75
      a 1=x ∧ twoLink a ∧
      b 1=(z ^^ (x && y)) ∧ b 3=x ∧ (twoLink b ↔ (x || y)=true) ∧
      c 1=(f x y z ^^ (b 1 && r) ^^ v) ∧ c 3=b 1 ∧
      Dispatch x b (run (row g (changed h 1) w) 73) ∧
      Dispatch (b 1) c (run (row g (changed h 3) w) 75) := by
  refine ⟨code f,fun x y z r v w => ?_⟩
  let g := code f
  let h := data x y z r v
  obtain ⟨i,j,a,_,_,_,_,_⟩ := bits x y z r v
  obtain ⟨u,p⟩ := start g h w
  obtain ⟨d,e,t⟩ := first_write g h w
  obtain ⟨o,c⟩ := second_write g h w
  have eq : bit h 0=x := i
  have ey : bit h 1=y := j
  have b := first_change g h w
  have s := second_change g h w
  rw [eq,ey] at e
  rw [eq] at b
  rw [←d] at c s
  refine ⟨u.trans i,(Logic.exact_test _).mpr p,d.trans a,t.trans i,?_,?_,c,b,s⟩
  · rw [Logic.exact_test,e]
  rw [d,a]
  exact o.trans (output f x y z r v)

theorem binary (f : Bool → Bool → Bool) :
    ∃ g : Ternary,∀ x y z r v : Bool,∀ w : Digits,
      let input := row g (data x y z r v) w
      let a := run input 73 1
      a=(z ^^ (x && y)) ∧ run input 75 1=(v ^^ (a && (r ^^ f x y))) := by
  obtain ⟨g,p⟩ := compile (fun x y z => (z ^^ (x && y)) && f x y)
  refine ⟨g,fun x y z r v w => ?_⟩
  obtain ⟨_,_,e,_,_,d,_⟩ := p x y z r v w
  refine ⟨e,?_⟩
  rw [d,←e]
  exact (show ∀ a b c d : Bool,((a && b) ^^ (a && c) ^^ d)=(d ^^ (a && (c ^^ b)))
    by decide) _ _ _ _

end Rule30.Grid.Feedback.Chain
