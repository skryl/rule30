import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionPack

/-!
Independent evaluation of many transitions. Every packed bit models the corresponding physical mask exactly.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Packed

def View (j : Nat) (x y : Mask) := Slice j x.ones y.ones ∧ Slice j x.zeros y.zeros

def push (n p : Nat) (a : Mask) : Mask :=
  ⟨pad n p a.ones,pad n (p ^^^ ones n) a.zeros⟩

def update (n : Nat) (a : Mask) (q : Nat × Nat) : Mask :=
  let b := push n q.2 a
  let c := push n q.1 b
  let yes := a.ones ||| b.ones
  let no := a.zeros &&& b.zeros
  ⟨(c.ones &&& no) ||| (c.zeros &&& yes), (c.zeros &&& no) ||| (c.ones &&& yes)⟩

abbrev Bus := Nat → Nat × Nat

def Satisfies (j : Nat) (q : Nat × Nat) (b : Pair) :=
  Slice j q.1 b.1.toNat ∧ Slice j q.2 b.2.toNat

def steps (n : Nat) (x : Mask) (f : Bus) : Nat → Mask
  | 0 => x
  | k+1 => update n (steps n x f k) (f k)

variable {j k n p : Nat} {x y : Mask} {c : Bool} {q : Nat × Nat} {b : Pair}
  {f : Bus} {g : Feed}

theorem push_ok (h : j<n) (r : Slice j p c.toNat) (z : View j x y) :
    View j (push n p x) (cons c y) :=
  ⟨pad_ok h r z.1,pad_ok h (opposite h r) z.2⟩

theorem update_ok (h : j<n) (s : Satisfies j q b) (z : View j x y) :
    View j (update n x q) (Decoder.grow y b) := by
  have a := push_ok h s.2 z
  have r := push_ok h s.1 a
  constructor <;> intro i l <;>
    simp only [update,Decoder.grow,Nat.testBit_or,Nat.testBit_and,
      r.1 _ l,r.2 _ l,a.1 _ l,a.2 _ l,z.1 _ l,z.2 _ l]

theorem steps_ok (h : j<n) (z : View j x y) (s : ∀i<k,Satisfies j (f i) (g i)) :
    View j (steps n x f k) (march y g k) := by
  induction k with
  | zero => exact z
  | succ k ih =>
    exact update_ok h (s k (by omega)) (ih (fun i q => s i (by omega)))

def codes (n : Nat) (p : Nat → Nat) : Bus := fun i =>
  (signal n (pack p n) (2*i),signal n (pack p n) (2*i+1))

def ticks (n : Nat) : Bus := fun i =>
  (if i%3=0 then ones n else 0,if i%3=1 then 0 else ones n)

theorem codes_ok (h : j<n) (p : Nat → Nat) (i : Nat) (l : i<44) :
    Satisfies j (codes n p i) (translate (p j) i) :=
  ⟨signal_ok h _ (by omega) p,signal_ok h _ (by omega) p⟩

theorem ticks_ok (h : j<n) (i : Nat) : Satisfies j (ticks n i) (three i) := by
  have z : Slice j 0 0 := by intro a b;simp
  have a := one_ok h
  rcases show i%3=0 ∨ i%3=1 ∨ i%3=2 by omega with r|r|r <;>
    simp only [ticks,three,r] <;> first | exact ⟨a,a⟩ | exact ⟨z,z⟩ | exact ⟨z,a⟩

end Packed

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
