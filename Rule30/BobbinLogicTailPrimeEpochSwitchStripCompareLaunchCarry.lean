import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareLaunchGate

/-! The western data at launch may depend on the program. For each
such western half separately, the whole line of XOR gates implements
the identity on its incoming bit. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch

def lineLength (n : Nat) := 90+12*n

def common (x y : Row) (p : Int) := ∀i, i<p → x i=y i

private theorem advanceWest {x y : Row} {p : Int} (h : common x y p) :
    common (Rule30.step x) (Rule30.step y) (p-1) := by
  intro i l
  rw [Rule30.step,Rule30.step,h (i-1) (by omega),h i (by omega),h (i+1) (by omega)]

private theorem pass {x y : Row} {p : Int} (h : common x y p) (l : x (p-1)=false) :
    (Rule30.step x (p-1) ^^ Rule30.step y (p-1))=(x p ^^ y p) := by
  rw [Rule30.step,Rule30.step,show p-1+1=p by omega,←h (p-1-1) (by omega),
    ←h (p-1) (by omega),l,localRule,localRule,Bool.false_or,Bool.false_or]
  exact (show ∀a b c : Bool, ((a ^^ b) ^^ (a ^^ c))=(b ^^ c) by decide) _ _ _

theorem signal (s d b : Bool) (n : Nat) (y : Row)
    (h : common (Rule30.run (row s d b n) 17) y 16) (j : Nat) (l : j≤lineLength n) :
    let x := row s d b n
    let u := Rule30.run x (17+j)
    let v := Rule30.run y j
    let i : Int := 16-↑j
    common u v i ∧ (u i ^^ v i)=(Rule30.run x 17 16 ^^ y 16) := by
  induction j with
  | zero =>
    dsimp only
    rw [Int.natCast_zero,Int.sub_zero]
    exact ⟨h,rfl⟩
  | succ j ih =>
    obtain ⟨g,f⟩ := ih (by omega)
    have w := (path s d b n j (by unfold ticks;unfold lineLength at l;omega)).1
    dsimp only
    rw [show (16:Int)-↑(j+1:Nat)=16-↑j-1 by omega]
    exact ⟨advanceWest g,(pass g w).trans f⟩

theorem identity (s d b : Bool) (n : Nat) (y : Row)
    (h : common (Rule30.run (row s d b n) 17) y 16) :
    let x := Rule30.run y (lineLength n)
    x (site n)=y 16 ∧ Rule30.step x (site n-1)=(b ^^ (d || y 16)) := by
  have g := signal s d b n y h (lineLength n) (Nat.le_refl _)
  dsimp only at g ⊢
  rw [show 17+lineLength n=ticks n by unfold ticks lineLength;omega,
    show (16:Int)-↑(lineLength n)=site n by unfold lineLength site;omega] at g
  obtain ⟨p,q,r⟩ := arriving s d b n
  have a := (gate s d b n).2.2.1
  have c := g.2
  rw [a] at c
  have k := Bool.xor_right_inj.mp c
  refine ⟨k,?_⟩
  rw [Rule30.step,show site n-1-1=site n-2 by omega,show site n-1+1=site n by omega,k,
    ←g.1 (site n-2) (by omega),←g.1 (site n-1) (by omega),p,q]
  rfl

end Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch
