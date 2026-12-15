import Rule30.WatchHeadForkRead

/-! Prepare the continuation by inverting the common waiting drive.
This is an initial-row formula only. The incoming data, the amount
and even the old accumulator are absent from the formula. -/
namespace Rule30.HeadFork
open Packet Plan.Packed Ruler HeadChip
open HeadLift (beat drive Rail Quiet)
open Quad.Glider.Courier (Below pull paste)

open Quad.Glider.Courier (pull_low pull_high)

def driver (j : Int) (p : Nat) : Row := fun i => if i=j then beat p else drive p

def gate (j : Int) (y : Row) := pull (fun i => decide (i<j-2)) y (j-4)

def preload (j : Int) (p : Nat) (y : Row) : Nat → Row
  | 0 => gate j y
  | t+1 => pull (driver j p) (preload j (p+1) y t) j

def Socket (y : Row) (j : Int) := Has y (j-6) 6 55

variable {x y : Row} {j : Int} {p t : Nat}

theorem driven (a : Rail x j p) (h : Below x (pull (driver j p) y j) j) :
    Below (frame x 1) y j := by
  let z := pull (driver j p) y j
  have eq : z j=beat p := by simp [z,pull_high,driver]
  have f : z (j+1)=drive p := by
    unfold z
    rw [pull_high _ _ _ _ (by omega),driver,if_neg (by omega)]
  have e : (z j || z (j+1))=drive p := by
    rw [eq,f,←a.1,←a.2]
    cases x j <;> rfl
  have u : x j=z j := a.1.trans eq.symm
  have r := h.next u
  intro i l
  refine Eq.trans ?_ (pull_low (driver j p) y j i l)
  change frame x 1 i=frame z 1 i
  rw [HeadGauge.tick,HeadGauge.tick,h i l]
  by_cases b : i=j-1
  · rw [b,show j-1+1=j by omega,show j-1+2=j+1 by omega,a.2,e]
  rw [r _ (by omega),r _ (by omega)]

theorem prepared (h : Below x (preload j p y t) j) (a : Quiet x j p t) :
    Below (frame x t) (gate j y) j := by
  induction t generalizing x p with
  | zero => rw [origin];exact h
  | succ t ih =>
    have b := a 0 (by omega)
    rw [origin,Nat.add_zero] at b
    rw [show t+1=1+t by omega,add]
    apply ih (driven b h)
    intro k l
    rw [←add,Nat.add_assoc]
    exact a _ (by omega)

theorem gateBits (h : Below x (gate j y) j) : Gate x j := by
  intro i l
  rw [h _ (by omega),gate,pull_high _ _ _ _ (by omega)]
  change (3:Nat).testBit i=decide (j-4+↑i<j-2)
  have e : ∀ v : Fin 4,(3:Nat).testBit v.val=decide (v.val<2) := by decide +kernel
  rw [e ⟨i,l⟩]
  exact decide_eq_decide.mpr (by dsimp;omega)

theorem gateLow (h : Below x (gate j y) j) : Below (frame x 1) y (j-4) :=
  fun i l => (h.tick i (by omega)).trans (pull_low _ _ _ _ l)

theorem saved (h : Below x (gate j y) j) (a : Socket y (j-4)) :
    Saved x j false := by
  have k := gateBits h
  let f (i : Nat) := x (j-10+↑i)
  let v : Fin 64 := ⟨pack f 6,pack_lt f 6⟩
  have u : Has x (j-10) 6 v.val := by
    intro i l
    simp [v,f,pack_bit,l]
  have w : Has x (j-10) 10 (join 1 6 v.val 3) :=
    u.append (by rw [show j-10+↑(6:Nat)=j-4 by omega];exact k)
  have g := Quad.Glider.after w 1 (m:=6) (by decide)
  have e : ∀ i : Fin 64,(∀ r : Fin 6,
      (evolve (join 1 6 i.val 3) 1).testBit r.val=(55:Nat).testBit r.val) →
      agree 10 (join 1 6 i.val 3) (state false)=true := by decide +kernel
  apply w.replace (Nat.le_refl _) (e v ?_)
  intro r
  rw [g _ r.isLt,gateLow h _ (by omega),a _ r.isLt]
  congr 1
  omega

end Rule30.HeadFork
