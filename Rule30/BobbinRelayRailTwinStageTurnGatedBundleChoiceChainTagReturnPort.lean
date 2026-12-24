import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTagReturnBoot
import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTagReturnLine

/-!
An arbitrary unary dividend arrives from a computed register. The
first low slot selects the matching command. In the middle of the
slot the quotient and its command have combined in one unary front.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Tag

namespace Return
open Flow

variable {f : Tape → Tape} {n B G M D t : Nat} {g : Bank}

def dividend (G D t : Nat) := G*t+t/D
def tick (B G D k : Nat) := 15*B+30870*(G*k)+15*(k/D)
def gate (x : Row) (B G D k : Nat) :=
  let u := tick B G D k
  Rule30.run x u (↑u+408-↑(45279*(G*k) : Nat))

def trigger (x : Row) (B G D t : Nat) :=
  (∀k<t,gate x B G D k=true) ∧ gate x B G D t=false

def date (B G k h a : Nat) :=
  15*B+30840*(G*(k+h))+15990*G+15*(G*k+G*(k+h)+a)
def read (x : Row) (B G k h a : Nat) :=
  let u := date B G k h a
  Rule30.run x u (↑u+408-↑(45279*(G*(k+h))+23483*G : Nat))

theorem contact (v : ∀s<M,g s<G) (p : 0<M) (x : Row) (B D k : Nat) :
    gate x B G D k=Flow.front (delayed x B) (punch G M g) (start G k)
      (2*(G*k)+k/D) := by
  dsimp only [gate,tick,Flow.front]
  rw [(boundary v p k).1,(boundary v p k).2,later]
  congr 1 <;> omega

theorem probe (v : ∀s<M,g s<G) (p : 0<M) (x : Row) (B k h a : Nat) :
    read x B G k h a=Flow.front (delayed x B) (punch G M g) (start G (k+h)+G)
      (G*k+G*(k+h)+a) := by
  dsimp only [read,date,Flow.front]
  rw [(center v p _).1,(center v p _).2,later]
  congr 1 <;> omega

theorem found (v : ∀s<M,g s<G) (p : 0<M)
    (w : Supports f n B (dividend G D t) 0) :
    trigger (original f n (punch G M g)) B G D t := by
  have h (k : Nat) := (Flow.screen w (punch G M g) (start G k)).1
  constructor
  · intro k z
    have y := h k
    rw [(every v p k).2.1,dividend] at y
    have l : k/D≤t/D := by
      by_cases e : 0<D
      · exact (Nat.le_div_iff_mul_le e).mpr
          (Nat.le_trans ((Nat.le_div_iff_mul_le e).mp (Nat.le_refl (k/D))) (Nat.le_of_lt z))
      simp [show D=0 by omega]
    have a := Nat.mul_lt_mul_of_pos_left z (Nat.lt_of_le_of_lt (Nat.zero_le _) (v 0 p))
    rw [contact v p,resumed w,y _ (by omega)]
    exact bne_iff_ne.mpr (by omega)
  have y := h t
  rw [(every v p t).2.1,dividend] at y
  rw [contact v p,resumed w,y _ (by omega)]
  exact bne_eq_false_iff_eq.mpr (by omega)

theorem unique {x : Row} {k : Nat} (a : trigger x B G D t) (b : trigger x B G D k) : t=k := by
  rcases Nat.lt_trichotomy t k with h|h|h
  · have e := b.1 t h;rw [a.2] at e;contradiction
  · exact h
  have e := a.1 k h;rw [b.2] at e;contradiction

theorem received (v : ∀s<M,g s<G) (p : 0<M)
    (w : Supports f n B (dividend G D t) 0) (h a : Nat) (b : a≤t/D+g (t%M)+1) :
    read (original f n (punch G M g)) B G t (M*h) a=(a != t/D+g (t%M)+1) := by
  have y := (Flow.screen w (punch G M g) (start G (t+M*h)+G)).1
  rw [(middle v p _).2.1,dividend,Nat.add_mul_mod_self_left] at y
  rw [probe v p,resumed w,y _ (by omega)]
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne];omega

/-- Waiting t/D full periods is sufficient for the entire output line
to be strictly after the trigger, even for unbounded quotients. -/
theorem follows (a : 0<G) (p : 0<M) (B D t z : Nat) :
    tick B G D t < date B G t (M*(t/D)) z := by
  have l : t/D≤M*(t/D) := Nat.le_mul_of_pos_left _ p
  have w : M*(t/D)≤G*(M*(t/D)) := Nat.le_mul_of_pos_left _ a
  rw [tick,date,Nat.mul_add]
  omega

end Return

end Tag

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
