import Rule30.BobbinRelayRailTwinStageTurnGatedParity

/-!
Every ordinary pulse advances to the other phase. The western half-line is restored after two pulses.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def packed (p : Bool) :=
  if p then 0x2aaaaaaaaaaaaaaaaaaaa0882bf5171df else 0x15555555555555555555556ecbf5171df

theorem low (p : Bool) : ∀i<130,strip p i=(packed p).testBit i := by
  have y : ∀i : Fin 130,strip p i.val=(packed p).testBit i.val := by
    cases p <;> decide +kernel
  exact fun i h => y ⟨i,h⟩

theorem connect {x : Tape} {p q : Bool} {w : Nat} {a : Trace}
    (t : tail x 51 p) (l : ∀i<130,x i=w.testBit i)
    (b : a.length≤39) (v : (p ^^ odd a.length)=q)
    (u : Repeat.manyBits a w%2^130=packed q%2^130) :
    fillTrace a x=strip q := by
  funext i
  by_cases z : i<130
  · rw [fillLocalMany l a _ z,Repeat.many_ok,low q _ z]
    have y := congrArg (fun w : Nat => w.testBit i) u
    simpa only [Nat.testBit_mod_two_pow,decide_eq_true z,Bool.true_and] using y
  rw [far t a _ (by omega),v,show strip q i=stripe q i from outside _ _ _ (by omega)]

theorem start : fillTrace (pulse.take 4) raw=strip false := by
  let w : Nat := 0x15555555555555555555558d0faf203d5
  have y : ∀i : Fin 130,raw i.val=w.testBit i.val := by decide +kernel
  exact connect (w:=w) (outside _ false) (fun i h => y ⟨i,h⟩)
    (by decide) rfl (by decide +kernel)

theorem onPulse (p : Bool) : fillTrace pulse (strip p)=strip (!p) := by
  apply connect (p:=p) (outside _ p) (low p) (by decide)
  · cases p <;> rfl
  cases p <;> decide +kernel

theorem cycles (r : Nat) :
    fillTrace (train pulse [] r) (strip false)=strip (odd r) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [train,fill_append,ih,onPulse,flip]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity
