import Rule30.LampSteerTable

/-! The data exposed by every test fit in the same prefix. One pass
consumes at most twelve known cells, since it prepends ten before
performing eleven radius-two updates in the moving coordinates. -/
namespace Rule30.LampSteer
open Quick.Seven.Library.Steer.Motor
open Packet Plan.Packed
set_option Elab.async false

def Same (k x y : Nat) := ∀ i < k, x.testBit i = y.testBit i

variable {k x y : Nat}

theorem Same.trim (h : Same k x y) {m : Nat} (l : m≤k) : Same m x y :=
  fun i hi => h i (by omega)

theorem Same.xor (h : Same k x y) (d : Nat) : Same k (x ^^^ d) (y ^^^ d) := by
  intro i l
  rw [Nat.testBit_xor,Nat.testBit_xor,h i l]

theorem Same.low (h : Same k x y) (m : Nat) (l : m≤k) : x%2^m=y%2^m := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  by_cases u : i<m
  · rw [h i (by omega)]
  simp [u]

theorem Same.turn (h : Same k x y) (l : 7≤k) : trigger x = trigger y := by
  have e : x%32=y%32 := h.low 5 (by omega)
  have f : x%64=y%64 := h.low 6 (by omega)
  have g : x%128=y%128 := h.low 7 (by omega)
  rw [trigger,trigger,e,f,g]

private theorem window {t : Nat} (h : Same (k+2*t) x y) :
    Same k (evolve x t) (evolve y t) := by
  induction t generalizing x y with
  | zero => exact h
  | succ t ih =>
    rw [evolve,evolve]
    apply ih
    intro i l
    simp only [update,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,
      h i (by omega),h (1+i) (by omega),h (2*1+i) (by omega)]

theorem Same.pass (h : Same (k+12) x y) : Same k (advance x) (advance y) := by
  apply window (t:=11)
  intro i hi
  simp only [join,Nat.one_mul,Nat.testBit_or,Nat.testBit_shiftLeft]
  by_cases l : 10≤i
  · rw [h (i-10) (by omega)]
  simp [l]

theorem same_scan {f : Nat → Bool} (hf : ∀ {a b}, Same k a b → f a = f b)
    (l : 7≤k) {n : Nat} (h : Same (k+12*n) x y) : scan f n x = scan f n y := by
  induction n generalizing x y with
  | zero => exact hf h
  | succ n ih =>
    rw [scan,scan,h.turn (by omega)]
    rw [show k+12*(n+1)=k+12*n+12 by omega] at h
    rw [ih h.pass]

theorem same_reach (h : Same 100 x y) {n : Nat} (l : n≤7) (b : Bool) :
    reaches x n b = reaches y n b := by
  apply same_scan (k:=7) _ (by decide) (h.trim (by omega))
  intro a c e
  cases b
  · have u : a%4=c%4 := e.low 2 (by decide)
    simp [settled,u]
  exact e.turn (by decide)

theorem same_landing (h : Same 100 x y) {n : Nat} (l : n≤7) (b : Bool) :
    scan (landing b) n x = scan (landing b) n y := by
  apply same_scan (k:=7) _ (by decide) (h.trim (by omega))
  intro a c e
  have u : a%4=c%4 := e.low 2 (by decide)
  have w : a%128=c%128 := e.low 7 (by decide)
  simp only [landing,settled,e.turn (by decide),u,w]

theorem same_checks (h : Same 100 x y) (b : Bool) : checks b x=checks b y := by
  have e := h 1 (by decide)
  have f := h 6 (by decide)
  have m : more x=more y := by rw [more,more,e,f]
  have c : count x=count y := by rw [count,count,e,f]
  unfold checks
  rw [e,m,c,same_landing h (n:=count y) (by unfold count;split <;> first | decide | split <;> decide),
    same_reach (h.xor 2) (n:=if y.testBit 1 then 1 else 0) (by split <;> decide),
    same_reach (h.xor 64) (n:=if more y then 1 else if y.testBit 1 then 0 else 4)
      (by split <;> first | decide | split <;> decide)]

theorem extend (g : Op) (a : Input) (high : Nat) :
    scan (fun x => (more x == (routes g).testBit a.val) && checks (answer g a) x) 29
      (initial g a high) = check g a := by
  apply same_scan (k:=100) _ (by decide)
  · intro i hi
    rw [initial,Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_false (by omega : ¬448≤i),
      Bool.false_and,Bool.or_false]
  intro x y e
  rw [same_checks e,more,more,e 1 (by decide),e 6 (by decide)]

end Rule30.LampSteer
