import Rule30.WatchHeadCanalFour
import Rule30.WatchHeadCanalOdd
import Rule30.WatchHeadCanalWireResult

/-! Eight is the least rate allowing a single raw program switch
strictly above a shared header origin to change a stationary detector
strictly below it. The initial data tap stays fixed and the eastern
tails are eventually blank. Wire realizes the bound. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Minimum
open Fast (Clock)
open Odd (Blank)

structure Switch (x y : Clock) : Prop where
  rate : x.P=y.P
  origin : x.d=y.d
  pin : x.tap 1=y.tap 1
  xblank : Blank x.x
  yblank : Blank y.x
  above : ∃ j>x.d, ∀ i, i≠j → x.x i=y.x i

variable {x y : Clock} (s : Switch x y)
include s

theorem Switch.low (i : Int) (l : i≤x.d) : x.x i=y.x i := by
  obtain ⟨j,h,a⟩ := s.above
  exact a i (by omega)

theorem Switch.odd (k : Nat) (h : x.P=1*(2*k+1)) : x.x=y.x := by
  funext i
  by_cases l : i≤x.d
  · exact s.low _ l
  have d := s.origin
  rw [Odd.one x s.xblank k h i (by omega),Odd.one y s.yblank k (s.rate.symm.trans h) i (by omega)]

theorem Switch.twice (k : Nat) (h : x.P=2*(2*k+1)) (t : Nat) (i : Int) (l : i<x.d) :
    run x.x t i=run y.x t i := by
  have p : Two.Paired (Odd.clock x 2 k s.xblank h)
      (Odd.clock y 2 k s.yblank (s.rate.symm.trans h)) :=
    ⟨rfl,rfl,s.origin,by rw [Odd.tap,Odd.tap,s.pin],s.low⟩
  exact p.stationary t i l

theorem Switch.four (h : x.P=4) : Four.Paired x y := by
  refine ⟨h,s.rate.symm.trans h,s.origin,s.pin,?_,s.low⟩
  obtain ⟨j,_,f⟩ := s.above
  rw [←s.origin]
  by_cases u : x.d+1=j
  · exact .inr (f _ (by omega))
  exact .inl (f _ u)

theorem Switch.trace (h : x.P<8) (t : Nat) (i : Int) (l : i<x.d) :
    run x.x t i=run y.x t i := by
  have z := x.positive
  rcases (show x.P=1*(2*(x.P/2)+1) ∨ x.P=2 ∨ x.P=4 ∨ x.P=6 by omega) with q|q|q|q
  · rw [s.odd _ q]
  · exact s.twice 0 q _ _ l
  · exact (s.four q).stationary _ _ l
  exact s.twice 1 q _ _ l

theorem Switch.bound (d : Detector) (l : d.start+↑d.pattern.length≤x.d)
    (h : ¬(d.eventually x.x ↔ d.eventually y.x)) : 8≤x.P := by
  by_cases q : x.P<8
  · exfalso
    apply h
    apply exists_congr
    intro t
    apply forall_congr'
    intro i
    rw [s.trace q _ _ (by omega)]
  omega

omit s


theorem blank (n : Nat) (p a b : Bool) : Blank (Wire.place n p a b) := by
  have z : Wire.bits p a b<2^41 := by cases p <;> cases a <;> cases b <;> decide +kernel
  refine ⟨Wire.root n+40,?_⟩
  intro i h
  have q := Wire.upper n p a b (i-Wire.root n).toNat
  rw [show Wire.root n+↑(i-Wire.root n).toNat=i by omega,Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le z (Nat.pow_le_pow_right (by decide) (by omega)))] at q
  exact q

theorem sharp (n : Nat) (b : Bool) :
    let x := Wire.sender n false true b
    let y := Wire.sender n true true b
    Switch x y ∧ x.P=8 ∧ 2≤x.d ∧
    ¬Watched.alarm.eventually x.x ∧ Watched.Control.First y.x (Wire.stamp n b) := by
  intro x y
  refine ⟨⟨rfl,rfl,?_,blank n _ _ _,blank n _ _ _,?_⟩,rfl,?_,
    Wire.timing n false true b,Wire.timing n true true b⟩
  · exact (Wire.literals n false true b).1.trans (Wire.literals n true true b).1.symm
  · refine ⟨Wire.root n+↑(37:Nat),by change Wire.root n+36<_;omega,?_⟩
    intro i h
    change Wire.place n false true b i=Wire.place n (!false) true b i
    rw [←(Wire.pins n false true b).1,flip,trial,if_neg h]
  change 2≤Wire.root n+36
  rw [(Wire.coordinates n).2.1]
  unfold site
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Minimum
