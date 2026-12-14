import Rule30.TransitDriftStrip
import Rule30.CompassBeamWidth

/-!
In the Ring layout the two taps of ranks one and two are adjacent.
The comparison with the alternating right exterior holds at all
ordinary times, so these are actual raw differences between launches.
-/
namespace Rule30.Transit.Drift.Hex
open Ruler (frame)
open HeadPilot (flat live q)
open Packet (evolve Has)
open Plan.Packed (ones)

/-- 2^(k+1) alternating bits. -/
def ribbon : Nat → Nat
  | 0 => 1
  | k+1 => ribbon k ||| (ribbon k <<< (2^(k+1)))

theorem ribbon_bit (k i : Nat) :
    (ribbon k).testBit i=decide (i<2^(k+1) ∧ i%2=0) := by
  induction k generalizing i with
  | zero =>
    cases i with
    | zero => decide
    | succ i =>
      rw [ribbon,Nat.testBit_add_one,show 1/2=0 by decide]
      simp
      omega
  | succ k ih =>
    rw [ribbon,Nat.testBit_or,Nat.testBit_shiftLeft,ih,ih,
      Bool.eq_iff_iff,Bool.or_eq_true,Bool.and_eq_true]
    simp only [decide_eq_true_eq]
    rw [Nat.pow_succ 2 (k+1),Nat.pow_succ 2 k]
    omega

def raw (L : Nat) := ribbon 13 <<< L

theorem flatHas (L : Nat) (e : L%2=0) (n : Nat) (h : n≤16384) :
    Has flat (-↑L) n (raw L) := by
  intro i hi
  rw [raw,Nat.testBit_shiftLeft,ribbon_bit,HeadPilot.flat,
    Bool.eq_iff_iff,Bool.and_eq_true]
  simp only [decide_eq_true_eq]
  omega

theorem negative (s t : Nat) (j : Int) (lo : j≤0) :
    frame (live s) t j=frame (q.stream s) t j := by
  rw [HeadPilot.live,HeadPilot.reference,←Ruler.add,←Ruler.add,HeadPilot.lower _ _ lo]

private theorem atTap {j i : Nat} (lo : i<16) (lim : 16+2*(32*2^j)≤16384)
    (e : evolve (raw 16) (32*2^j) &&& ones 16=2^i) :
    q.tap j= -16+i := by
  have h := flatHas 16 (by decide) _ lim
  have bits (k : Nat) (hk : k<16) :
      frame flat (32*2^j) (-16+k)=decide (k=i) := by
    have a := congrArg (fun v : Nat => v.testBit k) e
    dsimp only at a
    rw [Nat.testBit_and,Plan.Packed.ones_bit,decide_eq_true hk,Bool.and_true,
      Nat.testBit_two_pow,h.after (m:=16) _ (Nat.le_refl _) _ hk] at a
    rw [frame,show (-16:Int)+k+↑(32*2^j:Nat)= -↑(16:Nat)+↑(32*2^j:Nat)+k by omega]
    simpa [eq_comm] using a
  have m : Rightmost (frame flat (32*2^j)) flat (-16+i) := by
    constructor
    · rw [bits i lo,HeadPilot.flat,decide_eq_true (by rfl),decide_eq_false (by omega)]
      decide
    intro k g
    by_cases z : k<0
    · rw [show k= -16+↑(k+16).toNat by omega,bits _ (by omega),HeadPilot.flat,
        decide_eq_false (by omega),decide_eq_false (by omega)]
    rw [HeadPilot.alternating _ _ (by omega),HeadPilot.flat]
    rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq];omega
  have u := q.cell 0 j
  rw [Nat.zero_add,HeadPilot.reference,HeadPilot.reference,Nat.mul_zero,
    Nat.zero_add,Ruler.add] at u
  exact u.unique (Ruler.front m 1)

set_option maxRecDepth 8000 in
theorem taps : q.tap 1= -15 ∧ q.tap 2= -16 :=
  ⟨atTap (j:=1) (i:=1) (by decide) (by decide) (by decide +kernel),
    atTap (j:=2) (i:=0) (by decide) (by decide) (by decide +kernel)⟩

theorem fixed (s j k : Nat) (odd : k%2=1) (t : Nat) :
    frame (live (s+2^j*k)) t (q.tap j)≠frame (live s) t (q.tap j) := by
  have h : Rightmost (q.stream (s+2^j*k)) (q.stream s) (q.tap j) := by
    refine ⟨?_,q.periodic s j k⟩
    rw [q.stride,decide_eq_true odd];simp
  have l : q.tap j≤0 := Int.le_trans (Rotor.Front.Pair.Compass.Ring.left j)
    (by change (-2:Int)≤0;decide)
  rw [negative _ _ _ l,negative _ _ _ l]
  exact (Ruler.front h t).1

end Rule30.Transit.Drift.Hex
