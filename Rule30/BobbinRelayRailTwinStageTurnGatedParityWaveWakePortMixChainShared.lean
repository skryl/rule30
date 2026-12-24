import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainSupply

/-!
The same two-cell changes deliver the same command stream for either unknown debit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x y : Row} {o d H : Int} {t s : Nat}

/-- At the loading date all existing controls agree. In the far
western part of the initial row the common background has started. -/
def Shared (x y : Row) (o d : Int) (t : Nat) (H : Int) :=
  Agrees x y o o t t (d-1) ∧ (∀q : Int,q≤H+2*↑t → x q=y q)

theorem sharedEdit (x y : Row) (H : Int) (z p : Tape) (k : Nat) (q : Int)
    (a : x q=y q) : edit x H z p k q=edit y H z p k q := by
  induction k with
  | zero => exact a
  | succ k ih =>
    rw [edit,edit]
    cases z k <;> cases p k <;> simp [toggle,Wire.flipAt,ih]

theorem together (h : Shared x y o d t H) (z p : Tape) (k : Nat) :
    Agrees (edit x H z p k) (edit y H z p k) o o t t (d-1) := by
  intro a l
  by_cases e : ↑t+H≤o-↑t+a
  · unfold rail
    rw [untouched _ _ _ _ _ _ _ e,untouched _ _ _ _ _ _ _ e]
    exact h.1 _ l
  apply westCone (z:=H+2*↑t)
  · intro q w
    exact sharedEdit _ _ _ _ _ _ _ (h.2 q w)
  omega

theorem sameWire (h : Agrees x y o o t t (d-1)) (a : t≤s) :
    wire x o d s=wire y o d s := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le a
  have g := stays h j
  rw [wire,wire,g _ (by omega),g _ (by omega)]

def copy (x y : Row) (o d : Int) (s : Nat) (f : Feed) (k : Nat) : Row :=
  let H := intercept o d s
  let z := supply y H s f k
  edit x H z.1 z.2 k

theorem uniform (h : Shared x y o d t (intercept o d s)) (a : t≤s)
    (f : Feed) (k : Nat) : Delivers (copy x y o d s f k) o d s f k := by
  let z := supply y (intercept o d s) s f k
  intro i l
  exact (sameWire (together h z.1 z.2 k) (show t≤s+i by omega)).trans (emits _ _ _ _ _ _ i l)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain
