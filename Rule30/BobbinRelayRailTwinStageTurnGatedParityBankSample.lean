import Rule30.BobbinRelayRailTwinStageTurnGatedParityBankChart

/-!
The count remains in higher taps at the terminal result and through all its possible delays.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

theorem Split.steps {x y : Tape} {j : Nat} (h : Split x y j) (t : Nat) :
    Split (RingScan.steps x t) (RingScan.steps y t) j := by
  have a (f : Tape) : fill cold f=push f := by
    funext i
    match i with
    | 0 => rw [fill,push];cases f 0 <;> rfl
    | 1 => rw [fill,push];cases f 0 <;> rfl
    | i+2 => rfl
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [RingScan.steps,RingScan.steps,←a,←a]
    exact ih.step cold

/-- The first digit is the low bit of the pulse count at the parity receiver.
Every higher digit is the raw state at its own rank. -/
def signal (d m r : Nat) :=
  if m=0 then odd r else steps (cycle r) d (tap m)

theorem flip (d m r : Nat) :
    signal d m (r+2^m)=(!signal d m r) := by
  by_cases h : m=0
  · subst m
    exact Parity.flip r
  rw [signal,signal,if_neg h,if_neg h]
  have h' := ((pair m r).steps d).head
  generalize steps (cycle (r+2^m)) d (tap m)=b at *
  generalize steps (cycle r) d (tap m)=c at *
  cases b <;> cases c <;> first | rfl | contradiction

theorem observed {N i j m d : Nat} (u : i≤N) (v : j≤N) (c : Bool)
    (g : 1≤m) (s : d≤61) :
    layer (initial N i j c) (start (pulses N i j)+d) (tap m) =
      signal d m (pulses N i j) := by
  have a := deep g
  rw [cone _ _ _ _ (by omega),entered u v c (Nat.le_refl _),signal,if_neg (by omega)]

theorem later {N i j r m d : Nat} (u : i≤N) (v : j≤N) (c : Bool)
    (e : r≤pulses N i j) (g : 1≤m) (s : 2*d≤tap m) :
    layer (initial N i j c) (start r+d) (tap m) = signal d m r := by
  rw [cone _ _ _ _ s,entered u v c e,signal,if_neg (by omega)]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank
