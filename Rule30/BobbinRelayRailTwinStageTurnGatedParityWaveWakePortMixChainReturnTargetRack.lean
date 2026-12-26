import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnRead

/-!
A driven nine-lane window. The last five lanes need no initialization.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

structure Rack where
  face : Block
  right : Block
  bit : Bool
  deriving DecidableEq

def cells (x : Row) (o d : Int) (t : Nat) : Rack :=
  ⟨block x o d t,block x o (d+4) t,rail x o t (d+8)⟩

def push (p : Rack) (q : Pair) : Rack :=
  ⟨applyPair p.face q,applyPair p.right (p.face.c,p.face.y),
    p.right.c ^^ (p.right.y || p.bit)⟩

def perform (p : Rack) (f : Bool → Bool) :=
  push (push (push p (instruction f 0)) (instruction f 1)) (instruction f 2)

variable {x : Row} {o d : Int} {t s m k : Nat} {f : Plan} {r : Bool}

theorem next (x : Row) (o d : Int) (t : Nat) :
    cells x o d (t+1)=push (cells x o d t) (wire x o d t) := by
  have a := tick x o t (d+6)
  rw [show d+6+2=d+8 by omega,show d+6+1=d+7 by omega] at a
  rw [cells,nextBlock,nextBlock,a,push,cells]
  simp only [block,wire,show d+4-2=d+2 by omega,show d+4-1=d+3 by omega,
    show d+4+2=d+6 by omega,show d+4+3=d+7 by omega]

theorem runOne (h : Delivers x o d s (code r f) (length m)) (l : k<m) :
    cells x o d (s+length (k+1))=perform (cells x o d (s+length k)) (f k) := by
  have a (i : Nat) (u : i<3) :
      cells x o d (s+length k+i+1)=
        push (cells x o d (s+length k+i)) (instruction (f k) i) := by
    rw [next,Nat.add_assoc s,h (length k+i) (by unfold length;omega),listed r f k i u]
  rw [show s+length (k+1)=s+length k+2+1 by unfold length;omega,
    a 2 (by decide),a 1 (by decide),a 0 (by decide),Nat.add_zero]
  rfl

def loaded (b w : Bool) : Rack := ⟨home b,⟨true,b,b,false⟩,w⟩

/-- The control at D+6 is a copy of the bit at D+3. D+7 stays
    low. The update on D+8 therefore consumes its previous value. -/
theorem write {b w : Bool} (h : cells x o d t=loaded b w) :
    rail x o t (d+3)=b ∧ rail x o t (d+6)=b ∧
      rail x o t (d+7)=false ∧ rail x o t (d+8)=w ∧
      rail x o (t+1) (d+8)=(b ^^ w) := by
  have a : rail x o t (d+6)=b := by
    rw [show d+6=d+4+2 by omega]
    exact congrArg Block.c (congrArg Rack.right h)
  have e : rail x o t (d+7)=false := by
    rw [show d+7=d+4+3 by omega]
    exact congrArg Block.y (congrArg Rack.right h)
  have p : rail x o t (d+8)=w := congrArg Rack.bit h
  refine ⟨congrArg Block.y (congrArg Rack.face h),a,e,p,?_⟩
  have z := tick x o t (d+6)
  rw [show d+6+2=d+8 by omega,show d+6+1=d+7 by omega,a,e,p,Bool.false_or] at z
  exact z

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target
