import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLogicReturn

/-!
Three independent launch sites. The third lies outside the entire
light cone of the first NAND result. That result is routed, with
both polarities checked, to the control of the next multiplexer.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Return
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 9000000

def raw (c d e : Bool) := 0x9baca4d5+32*c.toNat+2048*d.toNat+2^35*e.toNat
def input (c d e : Bool) (v : Nat) := join 1 63 (raw c d e) v

theorem sites (c d e : Bool) (v i : Nat) :
    row (input c d e v) (↑i)=
      if i=5 then c else if i=11 then d else if i=35 then e
      else row (input false false false v) (↑i) := by
  have h (w : Nat) : row w (↑i)=w.testBit i := by
    have z := field w 0 i
    simp only [pin,Nat.mul_zero,Rule30.run,Int.natCast_zero,Int.sub_zero,Int.zero_add] at z
    exact z
  rw [h,h,input,input]
  by_cases l : i<63
  · rw [fixPrefix _ _ _ i l,fixPrefix _ _ _ i l]
    have m : ∀c d e,∀j : Fin 63,(raw c d e).testBit j.val=
        if j.val=5 then c else if j.val=11 then d else if j.val=35 then e
        else (raw false false false).testBit j.val := by decide +kernel
    exact m c d e ⟨i,l⟩
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),
    suffix _ _ _ _ (by omega),suffix _ _ _ _ (by omega)]

theorem first (c d e : Bool) (v : Nat) :
    let w := input c d e v
    pin w 2 0=true ∧ pin w 2 4=true ∧ pin w 2 6=c ∧
    pin w 3 0=c ∧ pin w 3 2=true ∧ pin w 3 5=d ∧ pin w 4 0=nand c d := by
  have m : ∀c d e,
      let t := prepare (raw c d e)
      let u := selected (raw c d e)
      t.testBit 0=true ∧ t.testBit 4=true ∧ t.testBit 6=c ∧
        u.testBit 0=c ∧ u.testBit 2=true ∧ u.testBit 5=d := by decide +kernel
  let w := input c d e v
  have f : SameLow 49 (prepare w) (prepare (raw c d e)) :=
    stepLocal four (stepLocal three (fixPrefix _ _ _))
  have g : SameLow 42 (selected w) (selected (raw c d e)) := stepLocal six f
  have h (i : Nat) (l : i<49) : pin w 2 i=(prepare (raw c d e)).testBit i := by
    have z : tape w 2=prepare w := (before w 0).1
    rw [field,z]
    exact f i l
  have t (i : Nat) (l : i<42) : pin w 3 i=(selected (raw c d e)).testBit i := by
    have z : tape w 3=selected w := (before w 0).2.1
    rw [field,z]
    exact g i l
  obtain ⟨a,b,p,q,r,s⟩ := m c d e
  have j := (t 0 (by decide)).trans q
  have k := (t 2 (by decide)).trans r
  have l := (t 5 (by decide)).trans s
  refine ⟨(h 0 (by decide)).trans a,(h 4 (by decide)).trans b,(h 6 (by decide)).trans p,j,k,l,?_⟩
  exact (enabled w 0 k).trans (by rw [show 6*0+3=3 by decide,j,l])

/-- A Boolean argument to the next four transfers. This separates
the contact from its higher neighbors in the local truth table. -/
def port (z : Nat) (a : Bool) := join 1 1 a.toNat (z >>> 1)

theorem unchanged (z : Nat) : port z (z.testBit 0)=z := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero =>
    rw [port,fixPrefix _ _ _ 0 (by decide)]
    cases z.testBit 0 <;> rfl
  | succ i =>
    rw [port,suffix _ _ _ _ (by omega),Nat.testBit_shiftRight]
    congr 1
    omega

theorem portLocal {x y : Nat} (a : Bool) (h : SameLow 35 x y) :
    SameLow 35 (port x a) (port y a) := by
  intro i l
  by_cases k : i<1
  · rw [port,port,fixPrefix _ _ _ i k,fixPrefix _ _ _ i k]
  rw [port,port,suffix _ _ _ _ (by omega),suffix _ _ _ _ (by omega),
    Nat.testBit_shiftRight,Nat.testBit_shiftRight]
  exact h _ (by omega)

theorem kernel (c d e a : Bool) (v : Nat) :
    let z := result (input c d e v)
    let w := again (port z a)
    w.testBit 0=(!a) ∧ w.testBit 6=(!a) ∧ w.testBit 4=(!a && c && d && !e) := by
  have m : ∀c d e a,
      let w := again (port (result (raw c d e)) a)
      w.testBit 0=(!a) ∧ w.testBit 6=(!a) ∧ w.testBit 4=(!a && c && d && !e) := by
    decide +kernel
  have p : SameLow 35 (result (input c d e v)) (result (raw c d e)) :=
    stepLocal six (stepLocal six (stepLocal four (stepLocal three (fixPrefix _ _ _))))
  have q : SameLow 7 (again (port (result (input c d e v)) a)) (again (port (result (raw c d e)) a)) :=
    stepLocal four (stepLocal three (stepLocal Clock.five (stepLocal three (portLocal a p))))
  dsimp only
  rw [q 0 (by decide),q 6 (by decide),q 4 (by decide)]
  exact m c d e a

theorem routed (c d e : Bool) (v : Nat) :
    let w := input c d e v
    pin w 8 0=(!pin w 4 0) ∧ pin w 8 6=(!pin w 4 0) ∧
    pin w 8 4=(!pin w 4 0 && c && d && !e) := by
  let w := input c d e v
  have p := kernel c d e ((result w).testBit 0) v
  dsimp only at p ⊢
  rw [show port (result (input c d e v)) ((result w).testBit 0)=result w from unchanged _] at p
  simp only [returnAt,field _ 4,context]
  exact p

theorem branch (c d e : Bool) (v : Nat) :
    let w := input c d e v
    pin w 4 0=nand c d ∧ pin w 8 6=(c && d) ∧
    pin w 9 0=(if pin w 4 0 then true else !e) ∧ pin w 9 0=(!(c && d && e)) := by
  let w := input c d e v
  have z : pin w 4 0=nand c d := (first c d e v).2.2.2.2.2.2
  obtain ⟨a,b,f⟩ := routed c d e v
  have h : pin w 9 0=choose (pin w 8 0) (pin w 8 4) (pin w 8 6) := mux w 1
  change pin w 4 0=_ ∧ pin w 8 6=_ ∧ pin w 9 0=_ ∧ pin w 9 0=_
  rw [h]
  unfold w at *
  rw [a,b,f,z]
  cases c <;> cases d <;> cases e <;> decide

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Return
