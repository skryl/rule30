import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetTurn

/-!
A list of separately programmable writes on a common physical strip, with optional counter ticks.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- Start with m unary instructions. Add only the alignment padding
    before the first independent destination. -/
def first (s U m k : Nat) := total s (m+7*(k+1)) U-7*(k+1)
def atSlot (p i : Nat) := p+7*i
def last (p k : Nat) := atSlot p (k+1)
def finish (p k n : Nat) := last p k+4*n

def script (f : Plan) (w : Nat → Bool) (m p k : Nat) : Plan := fun j =>
  if j<p then pad f m j else
  if j<last p k then slot (w ((j-p)/7)) ((j-p)%7) else Bool.not

theorem schedule (s U m k n : Nat) :
    let p := first s U m k
    let M := finish p k n
    m≤p ∧ p≤m+3 ∧ total s M U=M ∧ endAt s M U=s+length (last p k)+12*n := by
  intro p M
  have g := bound s (m+7*(k+1)) U
  unfold M p first finish last atSlot endAt total length at *
  omega

variable {x : Row} {o d : Int} {t s m k n p : Nat} {f : Plan} {r b : Bool}
  {w : Nat → Bool}

theorem slotCode {j : Nat} (q : j≤k) (f : Plan) (w : Nat → Bool) (m p : Nat) :
    ∀i<7,script f w m p k (atSlot p j+i)=slot (w j) i := by
  intro i a
  unfold script last atSlot
  rw [if_neg (by omega),if_pos (by omega),
    show (p+7*j+i-p)/7=j by omega,show (p+7*j+i-p)%7=i by omega]

theorem carryIn (f : Plan) (w : Nat → Bool) (m p k : Nat) (b : Bool) :
    ∀j≤p,result b (script f w m p k) j=result b f (min j m) := by
  intro j l
  rw [←padded]
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [result,result,ih (by omega)]
    rw [script,if_pos (by omega)]

theorem sequence (h : Delivers x o d s (code r (script f w m p k)) (length (finish p k n)))
    (a : block x o d (s+length p)=home b) :
    ∀j≤k,cells x o d (s+length (atSlot p (j+1)))=loaded b (w j) := by
  intro j v
  induction j with
  | zero =>
    exact fetch (k:=p) h (by unfold finish last atSlot;omega) a (slotCode v f w m p)
  | succ j ih =>
    have e : block x o d (s+length (atSlot p (j+1)))=home b :=
      congrArg Rack.face (ih (by omega))
    rw [show atSlot p (j+1+1)=atSlot p (j+1)+7 by unfold atSlot;omega]
    exact fetch h (by unfold finish last atSlot;omega) e (slotCode v f w m p)

theorem countdown (h : Delivers x o d s (code r (script f w m p k)) (length (finish p k n)))
    (a : block x o d (s+length p)=home b) :
    ∀i≤12*n,cells x o d (s+length (last p k)+i)=cycle i b (w k) := by
  have h1 := sequence h a k (Nat.le_refl _)
  have h2 (j : Nat) (q : last p k≤j) (_ : j<finish p k n) :
      script f w m p k j=Bool.not := by
    rw [script,if_neg (by unfold last atSlot at q;omega),if_neg (by omega)]
  intro i l
  exact coast h (by unfold finish;omega) h2 h1 _ (by unfold finish;omega)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target
