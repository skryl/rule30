import Rule30.Pulse
import Rule30.Register

/-!
Feed the arbitrary-width controlled toggle into an ordinary 16-opcode
program. All checkpoints on this row launch the *same* instruction list.
The target value may be different on every launch.
-/
namespace Rule30.Pulse
open Rule30.Register

private theorem shifted_cone {x y : Row} {t : Nat} {i d : Int}
    (agree : ∀ j, i - t ≤ j → j ≤ i + t → x (d+j) = y j) :
    run x t (d+i) = run y t i := by
  induction t generalizing i with
  | zero => exact agree i (by omega) (by omega)
  | succ t ih =>
    have near (j : Int) (hl : i-1 ≤ j) (hr : j ≤ i+1) :
        run x t (d+j) = run y t j :=
      ih (i:=j) (fun k lo hi => agree k (by omega) (by omega))
    rw [run,run,step,step,show d+i-1 = d+(i-1) by omega,
        show d+i+1 = d+(i+1) by omega, near (i-1) (by omega) (by omega),
        near i (by omega) (by omega), near (i+1) (by omega) (by omega)]

/-- A complete local continuation is available at every checkpoint.
At that tick, align site b of the continuation with the pulse target.
For the next t ticks, any output whose input window fits in the restored
data area and target agrees with the standalone run. -/
theorem continue_run {k : Nat} (left : Row) (c : Fin k → Bool) (m : Nat)
    (p : Nat → Bool) {n N : Nat} (h : n < N) {y : Row} {b : Int}
    (data : ∀ j, b-m ≤ j → j < b → y j = left (j-b))
    (target : y b = (left 0 ^^ (enabled c && parity p (n+1))))
    (t : Nat) (i : Int) (lo : b-m ≤ i-t) (hi : i+t ≤ b) :
    let L := 2*k-1
    let T := time L m n
    run (code (raw left c) L m p N) (T+t) (T-b+i) = run y t i := by
  dsimp only
  rw [run_add]
  apply shifted_cone
  intro j hlo hhi
  by_cases e : j = b
  · rw [e, Int.sub_add_cancel, target]
    exact controlled left c m p h
  rw [data j (by omega) (by omega)]
  have v := preserved (raw_input left c) m p h (j-b) (by omega) (by omega)
  rw [raw, if_pos (by omega), cell, show j-b+↑(time (2*k-1) m n) =
    ↑(time (2*k-1) m n)-b+j by omega] at v
  exact v

abbrev Program := List (Fin 16)

/-- Enough room for the complete cone of the eight-cell register. -/
def room (gs : Program) : Nat := 7 + 2*(sequence gs).length

def standalone (gs : Program) (a b : Bool) :=
  (encoder (fun _ => sequence gs)).row [a,b]

def wiring (gs : Program) (a b : Bool) : Row :=
  fun i => if -(room gs:Int) ≤ i then standalone gs a b (i+8) else false

/-- One finite initialization. Left and right tails are both zero. -/
def machine {k : Nat} (gs : Program) (a b : Bool) (c : Fin k → Bool)
    (p : Nat → Bool) (N : Nat) : Row :=
  code (raw (wiring gs a b) c) (2*k-1) (room gs) p N

theorem finite {k : Nat} (gs : Program) (a b : Bool) (c : Fin k → Bool)
    (p : Nat → Bool) (N : Nat) :
    ∀ i : Int, i < -(room gs:Int) ∨ 2*(time (2*k-1) (room gs) N:Int) ≤ i →
    machine gs a b c p N i = false := by
  intro i outside
  rw [machine]
  rcases outside with hi | hi
  · rw [data_site _ _ _ _ _ _ (by omega), raw, if_pos (by omega),
      wiring, if_neg (by omega)]
  exact fresh (raw_input _ _) _ _ _ i hi

private theorem at_eight (gs : Program) (a b : Bool) : standalone gs a b 8 = b :=
  (initial (fun _ => sequence gs) [] a b).data.result

private theorem same (gs : Program) (a b b' : Bool) (i : Int) (hi : i < 8) :
    standalone gs a b i = standalone gs a b' i := by
  have h := initial (fun _ => sequence gs) [] a b
  have h' := initial (fun _ => sequence gs) [] a b'
  by_cases far : i ≤ 0
  · exact (h.left i far).trans (h'.left i far).symm
  let q : Fin 7 := ⟨(i-1).toNat, by omega⟩
  have eq (v x y : Bool) (j : Fin 7) :
      (word v x).testBit j.val = (word v y).testBit j.val := by decide +revert
  rw [show i = (q.val:Int)+1 by unfold q; simp; omega]
  exact (h.data q.val (by omega)).trans ((eq a b b' q).trans (h'.data q.val (by omega)).symm)

/-- For each physical pulse, and each prefix of the user's instruction
list, the eight-cell register is present with the predicted state. -/
theorem execute {k : Nat} (xs ys : Program) (a b : Bool) (c : Fin k → Bool)
    (p : Nat → Bool) {n N : Nat} (h : n < N) :
    let gs := xs ++ ys
    let T := time (2*k-1) (room gs) n
    let t := (sequence xs).length
    let out := effect xs a (b ^^ (enabled c && parity p (n+1)))
    Loaded (fun j => run (machine gs a b c p N) (T+t) (T-8+(j-t))) (word out.1 out.2) := by
  let gs := xs ++ ys
  let value := b ^^ (enabled c && parity p (n+1))
  let y := standalone gs a value
  have data (j : Int) (lo : 8-(room gs:Int) ≤ j) (hi : j < 8) :
      y j = wiring gs a b (j-8) := by
    rw [wiring,if_pos (by omega),Int.sub_add_cancel]
    exact same _ _ _ _ j hi
  have target : y 8 = (wiring gs a b 0 ^^ (enabled c && parity p (n+1))) := by
    unfold y
    rw [at_eight, wiring, if_pos (by omega), Int.zero_add, at_eight]
  have bound : (sequence xs).length ≤ (sequence gs).length := by simp [gs, sequence]
  dsimp only
  intro i hi
  let t := (sequence xs).length
  have output := (computer xs ys a value).data i hi
  have low : 8-(room gs:Int) ≤ (i+1:Int)-t-t := by unfold room t; omega
  have high : (i+1:Int)-t+t ≤ 8 := by omega
  exact (continue_run (wiring gs a b) c (room gs) p h data target
    t (i+1-(t:Int)) low high).trans output

/-- Site T-t is the program's usual result tap, sampled after each
instruction prefix at tick T+t. -/
theorem result {k : Nat} (xs ys : Program) (a b : Bool) (c : Fin k → Bool)
    (p : Nat → Bool) {n N : Nat} (h : n < N) :
    let T := time (2*k-1) (room (xs++ys)) n
    let t := (sequence xs).length
    run (machine (xs++ys) a b c p N) (T+t) (T-(t:Int)) =
      (effect xs a (b ^^ (enabled c && parity p (n+1)))).2 := by
  have r := (execute xs ys a b c p h).result
  dsimp only at r ⊢
  rw [← r]
  congr 1
  omega

end Rule30.Pulse
