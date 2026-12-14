import Rule30.TransitRelayWait

/-!
Two fixed patterns identify the common output and the scan launch
on every tick. The markers move right at one site per tick, along
with the register. They require no clock input.
-/
namespace Rule30.Transit.Relay
open Ruler (frame)
open Plan.Packed (ones update)
open Packet (evolve)

def stamp (x : Row) (n : Nat) := StripBits.number (fun i => x (4+i)) n
def beat (x : Row) := stamp x 9 == 0x183
def done (x : Row) := stamp x 11 == 0x24a

private def cutWord (w n : Nat) := (w >>> 4) &&& ones n

private theorem measure {x : Row} {w : Nat} (p : Panel x w) (n : Nat) :
    stamp x n=cutWord w n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [cutWord,Nat.testBit_and,Nat.testBit_shiftRight,Plan.Packed.ones_bit]
  by_cases lt : i<n
  · rw [stamp,StripBits.label _ _ _ lt,decide_eq_true lt,Bool.and_true]
    simpa using p (4+i)
  rw [decide_eq_false lt,Bool.and_false]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (StripBits.small ..)
    (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt lt)))

private def check : Nat → Nat → Bool
  | 0, _ => true
  | n+1, w =>
    ((cutWord w 9 == 0x183) == decide (n+1=256)) &&
    ((cutWord w 11 == 0x24a) == decide (n+1=3)) && check n (update 1 w)

set_option maxRecDepth 4000 in
private theorem checked : check 256 0x781830=true := by decide +kernel

private theorem certify {n w : Nat} (p : check n w=true) {t : Nat} (lt : t<n) :
    (cutWord (evolve w t) 9 == 0x183)=decide (n=t+256) ∧
    (cutWord (evolve w t) 11 == 0x24a)=decide (n=t+3) := by
  induction t generalizing n w with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [check,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at p
      simpa [evolve] using p.1
  | succ t ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [check,Bool.and_eq_true] at p
      rw [evolve,show t+1+256=t+256+1 by omega,show t+1+3=t+3+1 by omega]
      simpa using ih p.2 (by omega)

theorem seed.period (t : Nat) (j : Int) (hi : 4≤j) :
    frame seed t j=frame seed (t%256) j := by
  have reset : ∀ i≥4, frame seed (256*(t/256)) i=seed i := clock.reset (t/256)
  have a := Ruler.same reset (t%256) j hi
  rwa [← Ruler.add,Nat.div_add_mod] at a

theorem seed.markers (t : Nat) :
    beat (frame seed t)=decide (t%256=0) ∧ done (frame seed t)=decide (t%256=253) := by
  have h (n : Nat) : stamp (frame seed t) n=cutWord (evolve 0x781830 (t%256)) n := by
    rw [← measure ((row.panel 0x781830).after (t%256))]
    unfold stamp
    congr 1
    funext i
    exact seed.period t _ (by omega)
  rw [beat,done,h,h]
  have a := certify checked (t:=t%256) (by omega)
  simpa only [show (256=t%256+256) ↔ (t%256=0) by omega,
    show (256=t%256+3) ↔ (t%256=253) by omega] using a

theorem State.markers (s : State) (g : Gate) (t : Nat) :
    (beat (frame (s.encode g) t)=true ↔ ∃ k, t=delay g+3+256*k) ∧
    (done (frame (s.encode g) t)=true ↔ ∃ k, t=delay g+256*k) := by
  have d := delay.bound g
  rw [encode,← Ruler.add,(seed.markers _).1,(seed.markers _).2,
    decide_eq_true_eq,decide_eq_true_eq]
  constructor
  · rw [start]
    constructor
    · intro h; exact ⟨t/256,by omega⟩
    rintro ⟨k,h⟩;omega
  rw [start]
  constructor
  · intro h;exact ⟨t/256,by omega⟩
  rintro ⟨k,h⟩;omega

end Rule30.Transit.Relay
