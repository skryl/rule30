import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainBlock

/-!
Every command consumes the previous output in the same autonomous run.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

abbrev Plan := Nat → Bool → Bool

def code (r : Bool) (f : Plan) : Feed
  | 0 => (true,false)
  | 1 => (!r,false)
  | 2 => (true,true)
  | 3 => (false,true)
  | 4 => (false,false)
  | k+5 => instruction (f (k/3)) (k%3)

def result (x : Bool) (f : Plan) : Nat → Bool
  | 0 => x
  | j+1 => f j (result x f j)

def length (m : Nat) := 5+3*m

theorem listed (r : Bool) (f : Plan) (k i : Nat) (l : i<3) :
    code r f (length k+i)=instruction (f k) i := by
  rw [show length k+i=3*k+i+5 by unfold length;omega,code,
    show (3*k+i)/3=k by omega,show (3*k+i)%3=i by omega]

variable {x : Row} {o d : Int} {s m : Nat} {r : Bool} {f : Plan}

theorem fires (a : Delivers x o d s (code r f) (length m)) {i : Nat}
    (l : i<length m) :
    block x o d (s+i+1)=applyPair (block x o d (s+i)) (code r f i) := by
  rw [nextBlock,a i l]

theorem startBlock (a : Delivers x o d s (code r f) (length m))
    (b : rail x o s (d+1)=true) :
    rail x o (s+4) (d+1)=true ∧ block x o d (s+5)=home (rail x o s d && !r) := by
  have p : block x o d (s+4)=prelude4 (block x o d s) r := by
    rw [fires a (i:=3) (by unfold length;omega),fires a (i:=2) (by unfold length;omega),
      fires a (i:=1) (by unfold length;omega),fires a (i:=0) (by unfold length;omega)]
    rfl
  have g : block x o d (s+4)=prelude4
      ⟨rail x o s d,true,rail x o s (d+2),rail x o s (d+3)⟩ r := by
    rw [p,block,b]
  have y := settle (rail x o s d) (rail x o s (d+2)) (rail x o s (d+3)) r
  refine ⟨(congrArg Block.b g).trans y.1,?_⟩
  rw [fires a (i:=4) (by unfold length;omega),g]
  exact y.2

theorem sequence (a : Delivers x o d s (code r f) (length m))
    (b : rail x o s (d+1)=true) :
    ∀j≤m,block x o d (s+length j)=home (result (rail x o s d && !r) f j) := by
  intro j l
  induction j with
  | zero => exact (startBlock a b).2
  | succ j ih =>
    have h (i : Nat) (u : i<3) :
        block x o d (s+length j+i+1)=
          applyPair (block x o d (s+length j+i)) (instruction (f j) i) := by
      rw [Nat.add_assoc s,fires a (by unfold length;omega),listed r f _ _ u]
    rw [show s+length (j+1)=s+length j+2+1 by unfold length;omega,
      h 2 (by decide),h 1 (by decide),h 0 (by decide),Nat.add_zero,ih (by omega),
      execute,result]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain
