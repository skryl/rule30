import Rule30.MotorLoopCausal

/-!
A check for a failed reset and permanent escape with an arbitrary upper
word. The worst-case loss of twelve bits per pass is too large here.
Use two single ticks and three applications of the packet loss table.
-/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Loop.Program.Prefix
open Packet Plan.Packed

variable {v w n k x : Nat}

private def single (n w : Nat) := n - (if w.testBit (n-1) then 1 else 2)

private theorem one_agree (h : v%2^n=w%2^n) :
    update 1 v % 2^single n w=update 1 w % 2^single n w := by
  apply bits_mod
  intro i hi
  unfold single at hi
  split at hi <;>
    simp only [update,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,
      mod_bits h (show i<n by omega), mod_bits h (show 1+i<n by omega)]
  · rename_i top
    by_cases left : 2*1+i<n
    · rw [mod_bits h left]
    rw [show 1+i=n-1 by omega,top,Bool.true_or,Bool.true_or]
  rw [mod_bits h (show 2*1+i<n by omega)]

private def triple (n w : Nat) :=
  if 6≤n then n - loss ((w >>> (n-6)) &&& 63) else 0

private theorem clip (h : v%2^n=w%2^n) {i : Nat} (hi : i<triple n w) :
    (evolve v 3).testBit i=(evolve (w &&& ones n) 3).testBit i := by
  let row : Row := fun j => v.testBit j.toNat
  have full : Above row 0 v := by intro j; simp [row]
  have start : Has row 0 n w :=
    fun k hk => (mod_bits h hk).symm.trans (full k).symm
  unfold triple at hi
  split at hi
  · rename_i hn
    exact ((full.after 3) i).symm.trans
      ((start.three (m:=i+1) hn (by omega)) i (by omega)).symm
  omega

private theorem three_agree (h : v%2^n=w%2^n) :
    evolve v 3 % 2^triple n w=evolve w 3 % 2^triple n w := by
  apply bits_mod
  intro i hi
  exact (clip h hi).trans (clip (v:=w) rfl hi).symm

/-- How many low bits are still guaranteed after a full pass. -/
def width (n w : Nat) :=
  let a := join 1 10 681 w
  let n₁ := single (n+10) a
  let b := update 1 a
  let n₂ := single n₁ b
  let c := update 1 b
  let n₃ := triple n₂ c
  let d := evolve c 3
  let n₄ := triple n₃ d
  triple n₄ (evolve d 3)

theorem advance_agree (h : v%2^n=w%2^n) :
    advance v % 2^width n w=advance w % 2^width n w := by
  have add : join 1 10 681 v % 2^(n+10) = join 1 10 681 w % 2^(n+10) := by
    apply bits_mod
    intro i hi
    have same : Plan.Packed.bit 1 (join 1 10 681 v) i 0 =
        Plan.Packed.bit 1 (join 1 10 681 w) i 0 := by
      by_cases small : i<10
      · rw [join_left (by decide) small,join_left (by decide) small]
      rw [join_right (by omega),join_right (by omega)]
      simp only [Plan.Packed.bit,Nat.one_mul,Nat.add_zero]
      exact mod_bits h (by omega)
    simpa [Plan.Packed.bit] using same
  exact three_agree (three_agree (three_agree (one_agree (one_agree add))))

private theorem trim (h : v%2^n=w%2^n) (le : k≤n) :
    v%2^k=w%2^k := bits_mod fun _ hi => mod_bits h (by omega)

def escapes (n w : Nat) : Nat → Bool
  | 0 => decide (2≤n) && w%4==2
  | k+1 => decide (7≤n) && !trigger w && escapes (width n w) (advance w) k

theorem silent (h : v%2^n=w%2^n) (ok : escapes n w k=true) :
    ¬Halts advance done v := by
  induction k generalizing n w v with
  | zero =>
    simp only [escapes,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
    exact escape ((trim h ok.1).trans ok.2)
  | succ k ih =>
    simp only [escapes,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ok
    rintro ⟨t,e⟩
    cases t with
    | zero =>
      change trigger v=true at e
      have l := trim h ok.1.1
      have no := ok.1.2
      simp only [trigger,decide_eq_true_eq,decide_eq_false_iff_not] at no e
      omega
    | succ t => exact ih (advance_agree h) ok.2 ⟨t,e⟩

/-- The guards of k complete resets, optionally checking the next failure. -/
def returns (fail : Bool) (n w : Nat) : Nat → Bool
  | 0 => !fail || (decide (62≤width n w) && !reuse (symbol (advance w)))
  | k+1 => decide (62≤width n w) && reuse (symbol (advance w)) &&
      returns fail (width (width n w) (advance w)) (advance (advance w)) k

private theorem observed (h : load x % 2^n=w%2^n) (le : 62≤width n w) :
    enabled x=reuse (symbol (advance w)) := by
  have low := trim (advance_agree h) le
  have e : symbol (advance (load x))=symbol (advance w) := by unfold symbol; omega
  exact congrArg reuse e

theorem counted {fail : Bool} (h : load x % 2^n=w%2^n) (ok : returns fail n w k=true) :
    runs x k ∧ (fail=true → enabled (state x k)=false) := by
  induction k generalizing n w x with
  | zero =>
    refine ⟨by intro i hi; omega,?_⟩
    intro stop
    simp [returns,stop] at ok
    exact (observed h ok.1).trans ok.2
  | succ k ih =>
    simp only [returns,Bool.and_eq_true,decide_eq_true_eq] at ok
    have en := (observed h ok.1.1).trans ok.1.2
    have e := advance_agree (advance_agree h)
    rw [←middle,(reload x).mpr en] at e
    obtain ⟨more,stop⟩ := ih e ok.2
    refine ⟨?_,stop⟩
    rintro (_|i) hi
    · exact en
    · exact more i (by omega)

end Rule30.Quick.Seven.Library.Steer.Motor.Loop.Program.Prefix
