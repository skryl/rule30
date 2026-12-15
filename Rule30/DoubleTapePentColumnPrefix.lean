import Rule30.DoubleTapePentColumnRead

/-! A checkable early segment for a ten-command map. This segment and
the leading ten samples of the next pass suffice for recognition. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.PeriodTest
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

open Beat (trace)
variable {v : Loop} {x y : Row} {u t w : Nat} {q : State}

def beginning (u t : Nat) : Bool :=
  if t<1118 then u.testBit t else Beat.plain true (t-1118)

structure Clean (u : Nat) : Prop where
  start : ∀ i : Fin 10,u.testBit i.val=(585:Nat).testBit i.val
  quiet : ∀ j : Fin 1118,¬∀ i : Fin 11,beginning u (j.val+i.val)=(1962:Nat).testBit i.val

structure Tested (v : Loop) (u : Nat) : Prop extends Clean u where
  cost : v.device.cost=10
  load : ∀ {x y : Row}, Down x (v.make y) → ∀ t<1118,trace x t=u.testBit t

private def last (j : Int) :=
  if j< -7 then stock 0 (j-54) else (110:Nat).testBit (j+7).toNat

private theorem known (i : Fin 17) :
    last (-17+i.val)=(112722:Nat).testBit i.val := by decide +revert +kernel

private theorem tail (y : Row) : Fits (fill 464 y) (-17) 17 112722 := by
  intro i hi
  rw [←show last (-17+↑i)=(112722:Nat).testBit i from known ⟨i,hi⟩,last,fill]
  split
  · rw [Quad.base.raw _ _ _ (by unfold Quad.cells;omega) (by unfold Quad.cells Quad.time;omega),
      show -17+↑i-52-2= -17+↑i-54 by omega]
  rfl

theorem tested (h : v.device.cost=10) (a : Beat.verify 17 112722 (keys v) w=true)
    (b : Beat.trail w 1118 1118=u) (c : Clean u) : Tested v u := by
  refine ⟨c,h,?_⟩
  intro x y d t l
  have f := down d
  rw [Loop.drift,h] at f
  have e := Beat.column f (safe v) a (tail y) (by rw [count h])
    (by rw [count h];decide) t (by rw [count h];exact l)
  change run (fun i => x (i-2)) t (-533)=_ at e
  rw [Recurrent.translate,count h,show 13*86=1118 by rfl,b] at e
  exact e

def pattern (u : Nat) (q : State) (t : Nat) :=
  if t<1118 then u.testBit t else Beat.clock true false q true t

theorem initial (u : Nat) (q : State) (l : t<1128) :
    pattern u q t=beginning u t := by
  rw [pattern,beginning]
  split
  · rfl
  rw [Beat.clock,Beat.strip,show Beat.period true=6566 by rfl,
    show Beat.delay true=1118 by rfl,if_neg (by omega),if_neg (by omega),if_neg (by omega),
    Beat.quiet _ _ _ (by omega)]

theorem Clean.read (a : Clean u) (q : State) (l : t<6566) :
    Beat.reads false (pattern u q) t ↔ q=0 ∧ t=1250 := by
  by_cases e : t<1118
  · refine iff_of_false ?_ (by omega)
    intro r
    apply a.quiet ⟨t,e⟩
    intro i
    rw [←show pattern u q (t+i.val)=(1962:Nat).testBit i.val from r i,initial _ _ (by omega)]
  have k := Beat.detect true false q true false (t:=t) l
  simp only [true_and,Bool.toNat_false,Nat.add_zero] at k
  rw [←k]
  apply forall_congr'
  intro i
  rw [pattern,if_neg (by omega)]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.PeriodTest
