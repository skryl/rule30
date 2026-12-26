import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetBinaryTrack

/-!
Place the thirteen-cell gate selector beside the loaded data and preserve every prior operation.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def panel (x : Row) (o d : Int) (t : Nat) (f : Op) :=
  splice x (intercept o d t) t
    (fun i => ((header f)[(i-(o-↑t+(d-13))).toNat]?).getD false)

def Selects (x : Row) (o d : Int) (t : Nat) (f : Op) :=
  strip x o t 13 (d-13)=header f

variable {x y : Row} {H o d : Int} {t n : Nat} {b w : Bool} {f : Op}

theorem readStrip (l : List Bool) (h : ∀i<l.length,
    rail x o t (d+↑i)=(l[i]?).getD false) : strip x o t l.length d=l := by
  induction l generalizing d with
  | nil => rfl
  | cons a l ih =>
    have e : rail x o t d=a := by simpa using h 0 (by simp)
    rw [List.length_cons,strip,e]
    congr 1
    apply ih
    intro i p
    rw [show d+1+↑i=d+↑(i+1:Nat) by omega]
    exact h (i+1) (by simp [p])

theorem configured (x : Row) (o d : Int) (t : Nat) (f : Op) :
    Keeps (panel x o d t f) x (intercept o d t) ∧ Selects (panel x o d t f) o d t f := by
  refine ⟨untouched _ _ _ _,?_⟩
  rw [Selects,←headerLength f]
  apply readStrip
  intro i p
  rw [headerLength] at p
  unfold panel rail
  rw [terminal _ _ _ _ _ (by unfold intercept;omega)]
  simp only [show (o-↑t+(d-13+↑i)-(o-↑t+(d-13))).toNat=i by omega]

theorem retainStrip (h : Keeps y x H) (l : H≤intercept o d t) :
    strip y o t n d=strip x o t n d := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    rw [strip,strip,h.lane (by unfold intercept at l;omega),
      ih (by unfold intercept at *;omega)]

theorem appendStrip (x : Row) (o d : Int) (t n m : Nat) :
    strip x o t (n+m) d=strip x o t n d ++ strip x o t m (d+↑n) := by
  induction n generalizing d with
  | zero => simp [strip]
  | succ n ih =>
    rw [Nat.succ_add,strip,strip,ih,List.cons_append,
      show d+1+↑n=d+↑(n+1:Nat) by omega]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary
