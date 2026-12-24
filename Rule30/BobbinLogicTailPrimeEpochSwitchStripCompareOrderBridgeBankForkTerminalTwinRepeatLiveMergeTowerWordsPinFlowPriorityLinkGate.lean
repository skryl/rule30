import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkTemplate

/-! A single approaching record is read at three receivers.
The spacing d selects the last Boolean gate. We include
the live input triples just before all three writes. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link
open Carrier (ray)

def op (d : Nat) (a b : Bool) :=
  if d=1 then !(a || b) else if d=2 then a && b else b

def last (d : Nat) (a b c : Bool) :=
  if d=1 then (a ^^ b ^^ c,!b,!(a && b))
  else if d=2 then ((!a && b) ^^ c,b,!a && b)
  else (c,b,false)

theorem table : ∀b a z c : Bool,∀e : Fin 5,
    let d := e.val+1
    let x := packet b a z c d
    let v := evolve x 4
    let w := evolve x 8
    (v.testBit 8,v.testBit 9,v.testBit 10)=(b ^^ c,!b,true) ∧
    (w.testBit 16,w.testBit 17,w.testBit 18)=last d a b c := by decide +kernel

theorem entries (b a z c : Bool) {d : Nat} (l : 0<d) :
    let x := packet b a z c (clipped d)
    let v := evolve x 4
    let w := evolve x 8
    (v.testBit 8,v.testBit 9,v.testBit 10)=(b ^^ c,!b,true) ∧
    (w.testBit 16,w.testBit 17,w.testBit 18)=last d a b c := by
  have g := table b a z c ⟨clipped d-1,by unfold clipped;omega⟩
  dsimp only at g ⊢
  rw [Nat.sub_add_cancel (show 1≤clipped d by unfold clipped;omega)] at g
  have f : last (clipped d) a b c=last d a b c := by
    unfold last clipped
    simp only [show min d 5=1 ↔ d=1 by omega,show min d 5=2 ↔ d=2 by omega]
  rw [f] at g
  exact g

theorem cone {x y : Row} (p : ∀i : Int,0≤i → i≤18 → x i=y i)
    (t : Nat) (i : Int) (l : 2*↑t≤i) (h : i≤18) :
    ray x t i=ray y t i := by
  induction t generalizing i with
  | zero => simpa [ray,Rule30.run] using p i (by omega) h
  | succ t ih =>
    rw [Carrier.advance,Carrier.advance,ih _ (by omega) (by omega),
      ih _ (by omega) (by omega),ih _ (by omega) h]

variable {x : Row} {d : Nat} {b a z c : Bool}

theorem lifted (p : Pair x d b c) (r : Installed x b a z)
    (t j : Nat) (l : 2*t≤j) (h : j≤18) :
    ray x (4*d+t) ↑j=(evolve (packet b a z c (clipped d)) t).testBit j := by
  rw [Carrier.add,cone (arrival p r) t ↑j (by omega) (by omega),atRay]

theorem triples (p : Pair x d b c) (r : Installed x b a z) :
    let v := ray x (4*d+4)
    let w := ray x (4*d+8)
    (v 8,v 9,v 10)=(b ^^ c,!b,true) ∧
    (w 16,w 17,w 18)=last d a b c := by
  have f := entries b a z c p.pos
  dsimp only at f ⊢
  rw [← lifted p r 4 8 (by decide) (by decide),← lifted p r 4 9 (by decide) (by decide),
    ← lifted p r 4 10 (by decide) (by decide),← lifted p r 8 16 (by decide) (by decide),
    ← lifted p r 8 17 (by decide) (by decide),← lifted p r 8 18 (by decide) (by decide)] at f
  exact f

theorem outcomes (p : Pair x d b c) (r : Installed x b a z) :
    ray x (4*d+1) 2=(b == c) ∧ ray x (4*d+5) 10=(b == c) ∧
    ray x (4*d+9) 18=(op d a b ^^ c) := by
  obtain ⟨m,f⟩ := triples p r
  refine ⟨equal p,?_,?_⟩
  · rw [Carrier.advance,show (10:Int)-2=8 by decide,show (10:Int)-1=9 by decide]
    obtain ⟨g,h,j⟩ := Prod.mk.inj m |>.imp_right Prod.mk.inj
    rw [g,h,j]
    cases b <;> cases c <;> decide
  rw [Carrier.advance,show (18:Int)-2=16 by decide,show (18:Int)-1=17 by decide]
  unfold last at f
  unfold op
  by_cases u : d=1 <;> by_cases v : d=2 <;> simp only [u,v,↓reduceIte] at f ⊢
  all_goals
    obtain ⟨g,h,j⟩ := Prod.mk.inj f |>.imp_right Prod.mk.inj
    rw [g,h,j]
    cases a <;> cases b <;> cases c <;> decide

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link
