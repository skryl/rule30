import Rule30.WatchHeadBalancesLap

/-!
The lap bit written after seven ticks is visible again at tick 186.
A single replacement there selects the following address, with both
data inputs and the comparison register U intact at tick 512.
-/
namespace Rule30.HeadBalances
open Ruler (frame)
open Packet (evolve)

def rewrite (x : Row) (q : Bool) := HeadSplit.put (frame x 186) (-13) q

private def finish (v : Bits) (q : Bool) :=
  let n := evolve v.word 186
  evolve ((n ^^^ (n &&& 16)) ||| 16*q.toNat) 326

def restored (v : Bits) (q : Bool) : Bits :=
  ⟨q,v.step.a,v.step.b,v.step.u,(finish v q).testBit 0⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
private theorem saved (v : Bits) :
    (evolve v.word 186).testBit 4 = (!v.q) := by
  rcases v with ⟨q,a,b,u,w⟩
  decide +revert +kernel

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 6000 in
private theorem checked (v : Bits) (r : Bool) :
    finish v r = (restored v r).word := by
  rcases v with ⟨q,a,b,u,w⟩
  decide +revert +kernel

variable {v : Bits} {x : Row}

theorem Port.again (h : Port x v) :
    frame x 186 (-13) = frame x 7 (-13) := by
  have a := Wire.after h 186 4
  exact a.symm.trans ((saved v).trans h.lap.2.2.1.symm)

theorem Port.clean (h : Port x v) : rewrite x (!v.q)=frame x 186 := by
  funext i
  rw [rewrite,HeadSplit.put]
  split
  · subst i;rw [h.again,h.lap.2.2.1]
  rfl

theorem Port.edit (h : Port x v) (q : Bool) :
    Port (frame (rewrite x q) 326) (restored v q) := by
  have f := Wire.after ((Wire.after h 186).reset q) 326
  rw [Port,←checked]
  exact f

theorem Port.select (h : Port x v) (q : Bool) :
    let x' := frame (rewrite x q) 326
    let y := frame x' 512
    x' (-13)=q ∧ x' (-14)=v.step.a ∧ x' (-15)=v.step.b ∧ x' (-16)=v.step.u ∧
    y (-14)=(v.step.a ^^ !q) ∧ y (-15)=(v.step.b ^^ q) := by
  have a := (h.edit q).read
  have b := (h.edit q).step.read
  exact ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,b.2.1,b.2.2.1⟩

theorem Port.use (h : Port x v) :
    let y := frame x 512
    let z := frame y 512
    let fresh := if v.q then y (-15) else y (-14)
    let other := if v.q then y (-14) else y (-15)
    fresh = (!(if v.q then v.b else v.a)) ∧
    other = (if v.q then v.a else v.b) ∧
    z (-16) = (y (-16) ^^ ((!v.q) || (fresh == other))) ∧
    z (-17) = (y (-17) ^^ (if v.q then !(y (-16) ^^ (fresh && other))
      else fresh || other)) := by
  have t (r : Bits) :
      let f := if r.q then r.step.b else r.step.a
      let o := if r.q then r.step.a else r.step.b
      f = (!(if r.q then r.b else r.a)) ∧ o = (if r.q then r.a else r.b) ∧
      r.step.step.u = (r.step.u ^^ ((!r.q) || (f == o))) ∧
      r.step.step.w = (r.step.w ^^ (if r.q then !(r.step.u ^^ (f && o)) else f || o)) := by
    rcases r with ⟨q,a,b,u,w⟩
    revert q a b u w
    decide +kernel
  have a := h.step.read
  have b := h.step.step.read
  dsimp only
  rw [a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2,b.2.2.2.1,b.2.2.2.2]
  exact t v

end Rule30.HeadBalances
