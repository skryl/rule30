import Rule30.DoubleRelayBobbinTrackHeddlePaceSharp

/-! The live decision at offset one survives as a physical
contact input. Every replacement returns to the same kind of
receiver after the remaining ten ticks. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Harvest
open Packet
open Plan.Packed (join)
open Center.Reverse (word short)
set_option Elab.async false

def service (x : Row) (u : Bool) := Settle.put (run x 1) 5 u

def reopen (x : Row) (u : Bool) := run (service x u) 10

variable {x : Row} {i n : Nat}

private def anchor := install fun i => decide (i≤4)

theorem strip (h : Hold.Safe x true) (u : Bool) :
    Has (service x u) (-10) 15 0xd5a := by
  have g : ∀j : Fin 15, (0xd5a : Nat).testBit j.val=
      Rule30.step anchor (-10+↑j.val) := by decide +kernel
  have eq (i : Int) (l : i≤4) : x i=anchor i := by
    by_cases a : i<2
    · rw [h.1.west i a]
      simp [anchor,install,a]
    rcases (show i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl
    · exact h.result.1
    · exact h.result.2.1
    exact h.result.2.2
  intro j l
  rw [g ⟨j,l⟩,service,Settle.put,if_neg (by omega)]
  let k : Int := -10+↑j
  change Rule30.step anchor k=Rule30.step x k
  rw [Rule30.step,Rule30.step,eq _ (by omega),eq _ (by omega)]
  by_cases a : k+1≤4
  · rw [eq _ a]
  rw [show k=4 by omega,localRule,localRule,show anchor 4=true by rfl,
    Bool.true_or,Bool.true_or]

private theorem on (h : Hold.Safe x true) (u : Bool) : On (service x u) 1 := by
  have a := h.1.always 1
  refine ⟨fun i g => ?_,a.fixed,?_⟩
  · change service x u i=_
    rw [service,Settle.put,if_neg (by omega)]
    exact a.base i g
  have q : ∀z : Fin 64, z.val%32=3 → (mask 1).testBit z.val=true := by decide +kernel
  apply q ⟨word (service x u) 0 6,short ..⟩
  change word (service x u) 0 6%2^5=3
  rw [Center.Reverse.crop]
  have e (i : Nat) (j : i<5) : service x u (0+↑i)=(0xd5a : Nat).testBit (10+i) := by
    rw [strip h u _ (by omega),show (-10+↑(10+i):Int)=0+↑i by omega]
  rw [word,word.eq_2,word.eq_2,word.eq_2,word.eq_2,word.eq_1]
  have e0 : service x u 0=true := e 0 (by decide)
  have e1 : service x u 1=true := e 1 (by decide)
  have e2 : service x u 2=false := e 2 (by decide)
  have e3 : service x u 3=false := e 3 (by decide)
  have e4 : service x u 4=false := e 4 (by decide)
  simp [e0,e1,e2,e3,e4]

private theorem continues (h : On x 1) (n : Nat) : On (run x n) ((1+n)%11) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [run,show (1+(n+1))%11=((1+n)%11+1)%11 by omega]
    exact ih.next (by omega)

theorem advance {k z : Nat} (h : Hold.Safe x true) (u : Bool)
    (r : Has (service x u) 5 (k+5) z) :
    Has (reopen x u) 0 k (evolve (join 1 15 0xd5a z) 10) := by
  have p : Has (service x u) (-10+↑(15:Nat)) (k+5) z := r
  exact ((strip h u).append p).after 10 (by omega : k+2*10≤15+(k+5))

set_option maxHeartbeats 5000000 in
private theorem checked : ∀z : Fin 1024,∀j : Fin 3,
    (evolve (join 1 15 0xd5a z.val) 10).testBit (2+j.val)=true := by decide +kernel

theorem restart (h : Hold.Safe x true) (u : Bool) : Hold.Safe (reopen x u) true := by
  have a : Ready (reopen x u) := start.mpr (continues (on h u) 10)
  let z := word (service x u) 5 10
  have p : Has (service x u) 5 (5+5) z := fun _ l => Center.word_bit _ _ l
  have q := advance h u p
  have r (j : Fin 3) := (q (2+j.val) (by omega)).symm.trans (checked ⟨z,short ..⟩ j)
  exact Hold.high a (r 0) (r 1) (r 2)

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Harvest
