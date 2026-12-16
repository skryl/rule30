import Rule30.PentaSpliceChimeStrip
import Rule30.CenterGap

/-! A five-cell delimiter in the moving packet. Its proof only
uses the strip through site −5 at the instruction row, hence
covers interventions on the generated command at site −4. -/
namespace Rule30.Penta.Splice.Chime
open Packet Plan.Packed
open Center.Reverse (word)
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {t n a m s : Nat} {j : Int} {d : Bool} {z : Tape}

/-- A five-cell policy. Low bit at the western end. -/
def stride (a : Nat) := (0x2504224d : Nat).testBit a
def flag (a : Nat) := a==24

/-- Expected displacements, used in the proof only. -/
def motion (t : Nat) := (0x1495a4ad256582095 : Nat).testBit t
def steps : Nat → Nat
  | 0 => 0
  | t+1 => steps t+(motion t).toNat

def seat (t : Nat) : Int := -9-↑(steps t)

private theorem small : ∀i : Fin 65,steps i.val≤27 := by decide +kernel

def Correct (x : Row) (t : Nat) :=
  let v := word x (seat t) 5
  stride v=motion t ∧ flag v=decide (t=13)

private def drop (n a : Nat) := if a.testBit (n-1) then 1 else 2

private theorem advance (h : Has x j n a) :
    Has (Rule30.step x) (j+1) (n-drop n a) (update 1 a) := by
  intro i hi
  unfold drop at hi
  by_cases e : i+2<n
  · exact h.after (m:=n-2) 1 (by omega) i (by omega)
  split at hi
  next g =>
    have q : a.testBit (i+1)=true := by rw [show i+1=n-1 by omega];exact g
    have eq := update_bit (L:=1) (i:=i) (j:=0) a
    simp only [Plan.Packed.bit,Nat.one_mul,Nat.add_zero,h i (by omega),q,localRule,Bool.true_or] at eq
    have u := (h (i+1) (by omega)).symm.trans q
    rw [eq,Rule30.step,localRule,show j+1+↑i=j+↑(i+1:Nat) by omega,u,
      show j+↑(i+1:Nat)-1=j+↑i by omega,Bool.true_or]
  next => omega

private def off (t : Nat) := 102-steps t-t
private def check (t n a : Nat) : Nat → Bool
  | 0 => true
  | m+1 =>
    let v := (a >>> off t) &&& ones 5
    (decide (off t+5≤n) && (stride v==motion t) && (flag v==decide (t=13))) &&
      check (t+1) (n-drop n a) (update 1 a) m

private theorem value (h : Has x (-111+↑t) n a) (u : t<65) (q : off t+5≤n) :
    word x (seat t) 5=(a >>> off t) &&& ones 5 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,ones_bit]
  by_cases l : i<5
  · rw [Center.word_bit _ _ l,decide_eq_true l,Bool.and_true,
      Nat.testBit_shiftRight,h _ (by omega)]
    have r : steps t≤27 := small ⟨t,u⟩
    congr 1
    unfold seat off
    omega
  rw [decide_eq_false l,Bool.and_false]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..)
    (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem sound (h : Has x (-111+↑t) n a) (g : check t n a m=true)
    (e : t+m≤65) (u : s<m) : Correct (run x s) (t+s) := by
  induction m generalizing x t n a s with
  | zero => omega
  | succ m ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at g
    obtain ⟨⟨⟨q,r⟩,w⟩,k⟩ := g
    cases s with
    | zero =>
      simp only [Nat.add_zero,run,Correct,value h (by omega) q]
      exact ⟨r,w⟩
    | succ s =>
      have b := advance h
      rw [show (-111:Int)+↑t+1= -111+↑(t+1:Nat) by omega] at b
      rw [show t+(s+1)=t+1+s by omega,show s+1=1+s by omega,run_add]
      exact ih b k (by omega) (by omega)

set_option maxHeartbeats 5000000 in
private theorem verified (p b c d : Bool) :
    let a := start p b c d
    check 0 119 a 13=true ∧ check 13 94 (join 1 93 (evolve a 13) 1) 52=true := by
  cases p <;> cases b <;> cases c <;> cases d <;> decide +kernel

theorem before (h : z.live x n d) (g : t<13) : Correct (run x t) t := by
  have l := sound (t:=0) (loaded h)
    (verified (z.code n).1 (z.code n).2 (z.code (n+1)).2 d).1 (by decide) g
  simpa using l

theorem after (h : z.live x n d) (g : t<52)
    (e : ∀j : Int,j≤ -5 → run x 13 j=y j) :
    Correct (run y t) (13+t) := by
  have l := (loaded h).after (m:=93) 13 (by decide)
  have q : run x 13 (-5)=true :=
    ((lowBits h.read) 1 (by decide)).symm.trans (by
      cases (z.code n).2 <;> cases d <;> decide)
  have r := l.append (m:=1) (b:=1) (by
    intro i hi
    rw [show i=0 by omega]
    exact q.symm)
  apply sound (x:=y) _ (verified (z.code n).1 (z.code n).2 (z.code (n+1)).2 d).2
    (by decide) g
  intro i w
  rw [r _ w,e _ (by omega)]

theorem delimit (h : z.live x n d) (g : t<65) : Correct (run x t) t := by
  by_cases u : t<13
  · exact before h u
  rw [show t=13+(t-13) by omega,run_add]
  exact after h (by omega) (fun _ _ => rfl)

end Rule30.Penta.Splice.Chime
