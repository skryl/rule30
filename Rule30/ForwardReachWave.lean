import Rule30.ForwardWall

/-!
At the front of an expanding finite row, number sites back from the
last one. The first 4,260 bits admit a sixteen-phase orbit. One bit
29 places behind the front selects the phase even if only that bit
is changed and the rest of the front is left in its original state.
-/
namespace Rule30.ForwardReach

def depth := 4260

/-- The update in coordinates attached to the moving front. -/
def rise (w : Nat) :=
  ((w <<< 2) ^^^ ((w <<< 1) ||| w)) &&& (2^depth-1)

def flow (w : Nat) : Nat → Nat
  | 0 => w
  | t+1 => rise (flow w t)

theorem flow_add (w t u : Nat) : flow w (t+u)=flow (flow w t) u := by
  induction u with
  | zero => rfl
  | succ u ih => rw [←Nat.add_assoc,flow,ih,flow]

/-- Phase zero as an ordinary natural number, least significant bit first.
The equalities below check it directly against the orbit of a single one. -/
def origin : Nat :=
  0xfb60b93a8a020350b8adf82c2c6dc2f247122f85fe9c32aa396fb79438857560df83d61e3fe43787d1f1a2034687fb2ccb44647e6edb6f33d735bb3ce6187c49b0edcede555cb91f8667a142cbadaf4b55ca22a328e51ee18bd73b70b68cbc9a616d345bcc26ecf18dc1f19f1cbc23fac2fbc0b4f2a256614d33b869a706ab625ee74edd0ddaddbe64026d3661d06fd60878be47274e28442cab040e5a43514c338eba1f0c805f461b739a8adcc7b787aca1f3a73c7dee92348aa8fda6f9e52ca8c3f05759c5233d3dd95c5bbedcbc8bfc8c1fa441a730f55fe11aa503cdc15ab747f100a2910d9790f98e9a09ea18729f0d1541185644b5420f6f4ac8e461e895d36894a4886392842a81695bbd79dd1000d46a06a0b5778da869b6948ab69de79177973d59d5d73589c26c12427b1a93c9806ed3953aeb957097e77e9e8717076b49dca3085676b59aa5a9d1b1537c65cb44dccf2e693d309a7e8ec5cafbdf400cc79cf3bc9f4fe19d974cad683715d34a38dd6c97fe84f9233a87ebff7c45a35ffa45cdc94e27f27a8c3088dcc01a2bc2666c085305d304f460c22b9024926199afa1211c614eeced2a141b0e7a4d68cd50779989d4b6ebdd90cf5e5db465cad7778e3eb0df9ed347ce63314ad81f1735ea988d3c38230ba31c434895b82ad3e12007e5ee291e772c08e3811b931c63e4023be658e57fe944a96853a314f81afeaafaaafd974d21462e2bd062e7e17e2f1e713

def wave (t : Nat) := flow origin (t%16)

def delay (q : Bool) := if q then 0 else 4

def signal (q : Bool) := wave (delay q)

def change (w : Nat) := w ^^^ 2^29

/-- Leading 38 bits with the output of a mode-one controller at bit 29. -/
def launchWord (y q : Bool) : Nat :=
  0x2182f1e713 ||| (y.toNat <<< 30) ||| (q.toNat <<< 29)

theorem loop : flow origin 16=origin := by decide +kernel

theorem invariant (t : Nat) : flow origin t=wave t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h : t<16
    · rw [wave,Nat.mod_eq_of_lt h]
    rw [show t=16+(t-16) by omega,flow_add,loop,ih _ (by omega)]
    simp [wave]

theorem wave_add (t u : Nat) : flow (wave t) u=wave (t+u) := by
  rw [←invariant,←flow_add,invariant]

theorem tap (q : Bool) :
    (signal q).testBit 29=q ∧ (signal q).testBit 4255=true := by
  cases q <;> decide +kernel

def Settles (w : Nat) (q : Bool) := flow w 6400=signal q

def Warm (w : Nat) (q : Bool) :=
  w.testBit 29=q ∧ Settles w q ∧ Settles (change w) (!q)

theorem settled {w : Nat} {q : Bool} (h : Settles w q) (t : Nat) (ht : 6400≤t) :
    flow w t=wave (delay q+t) := by
  rw [show t=6400+(t-6400) by omega,flow_add,h,signal,wave_add]
  unfold wave
  exact congrArg (flow origin) (by omega)

theorem change_twice (w : Nat) : change (change w)=w := by
  simp [change,Nat.xor_assoc]

theorem changed {w : Nat} {q : Bool} (h : Warm w q) : Warm (change w) (!q) := by
  refine ⟨?_,h.2.2,?_⟩
  · rw [change,Nat.testBit_xor,h.1,Nat.testBit_two_pow]
    simp
  · rw [change_twice,Bool.not_not]
    exact h.2.1

set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

theorem one_settles : Settles 1 true := by
  unfold Settles
  decide +kernel

theorem signal_warm (q : Bool) : Warm (signal q) q := by
  refine ⟨(tap q).1,?_,?_⟩
  · unfold Settles signal
    rw [wave_add]
    cases q <;> rfl
  · unfold Settles
    cases q <;> decide +kernel

theorem launch_warm (y q : Bool) : Warm (launchWord y q) q := by
  have ok : ∀ a b, Settles (launchWord a b) b := by
    intro a b
    unfold Settles
    cases a <;> cases b <;> decide +kernel
  refine ⟨?_,ok y q,?_⟩
  · cases y <;> cases q <;> decide +kernel
  · rw [show change (launchWord y q)=launchWord y (!q) by
          cases y <;> cases q <;> decide +kernel]
    exact ok _ _

end Rule30.ForwardReach
