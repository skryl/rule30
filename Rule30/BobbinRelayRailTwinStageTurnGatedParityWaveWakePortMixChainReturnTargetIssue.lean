import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetCover

/-!
Compile consecutive incoming pair requests with a common western patch for both alternatives.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def aim (H : Int) (s : Nat) (p : Pair) : Row :=
  fun i => if i=↑s+H-1 then p.2 else p.1

def extend (x : Row) (o d : Int) (s : Nat) (p : Pair) :=
  let H := intercept o d s
  splice x H s (aim H s p)

def issue (x : Row) (o d : Int) (s : Nat) (f : Feed) : Nat → Row
  | 0 => x
  | k+1 => extend (issue x o d s f k) o d (s+k) (f k)

variable {x y : Row} {o d : Int} {s : Nat}

theorem kept (x : Row) (o d : Int) (s : Nat) (p : Pair) :
    Keeps (extend x o d s p) x (intercept o d s) :=
  untouched _ _ _ _

theorem requested (x : Row) (o d : Int) (s : Nat) (p : Pair) :
    wire (extend x o d s p) o d s=p := by
  unfold wire extend rail
  simp only
  rw [terminal _ _ _ _ _ (by unfold intercept;omega),
    terminal _ _ _ _ _ (by unfold intercept;omega),aim,aim,
    if_neg (by unfold intercept;omega),if_pos (by unfold intercept;omega)]

theorem issues (x : Row) (o d : Int) (s : Nat) (f : Feed) (k : Nat) :
    Keeps (issue x o d s f k) x (intercept o d s) ∧
      Delivers (issue x o d s f k) o d s f k := by
  induction k with
  | zero => exact ⟨fun _ _ => rfl,fun _ l => False.elim (by omega)⟩
  | succ k ih =>
    rw [issue]
    have p := kept (issue x o d s f k) o d (s+k) (f k)
    refine ⟨ih.1.comp p (by unfold intercept;omega),?_⟩
    intro i l
    by_cases h : i=k
    · rw [h,requested]
    rw [p.pair (by unfold intercept;omega),ih.2 _ (by omega)]

theorem covered (a : Boundary x y (intercept o d s) s) (f : Feed) (k : Nat) :
    Boundary (issue x o d s f k) (issue y o d s f k) (intercept o d (s+k)) (s+k) := by
  induction k with
  | zero => exact a
  | succ k ih =>
    rw [issue,issue]
    exact cover ih _ (by unfold intercept;omega)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target
