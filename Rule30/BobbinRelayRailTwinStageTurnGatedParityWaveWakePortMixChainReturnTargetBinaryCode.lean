import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetBinaryFace

/-!
A common thirteen-cell interface for all sixteen binary truth tables.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

abbrev Op := Bool → Bool → Bool

def flags : Bool → Bool → Bool → Bool → List Bool
  | false,false,false,false => [true,true,true,false,false,true,false,true,false,false,false,false,false]
  | true,false,false,false => [true,false,false,true,true,true,false,true,false,true,true,false,false]
  | false,true,false,false => [true,true,true,false,false,false,true,true,true,false,false,false,false]
  | true,true,false,false => [false,true,false,true,false,false,true,false,true,false,true,false,false]
  | false,false,true,false => [false,false,true,false,true,true,false,false,false,false,false,true,false]
  | true,false,true,false => [false,false,false,false,true,true,false,false,false,false,false,false,false]
  | false,true,true,false => [true,true,false,true,false,false,false,false,false,false,false,false,false]
  | true,true,true,false => [true,true,false,true,false,false,false,false,false,true,false,false,false]
  | false,false,false,true => [true,true,false,true,false,true,false,true,true,false,false,false,false]
  | true,false,false,true => [true,false,false,false,true,true,false,true,false,false,false,false,false]
  | false,true,false,true => [true,true,false,false,false,false,true,false,false,true,false,false,false]
  | true,true,false,true => [true,false,true,false,true,true,true,false,false,true,true,true,false]
  | false,false,true,true => [false,true,false,true,false,false,true,true,false,false,true,false,false]
  | true,false,true,true => [true,false,true,true,true,true,false,false,true,false,true,true,false]
  | false,true,true,true => [false,false,false,false,true,false,true,false,true,false,true,false,false]
  | true,true,true,true => [true,true,false,true,false,true,false,true,false,false,false,false,false]

def header (f : Op) := flags (f false false) (f false true) (f true false) (f true true)

def packet (f : Op) (b w u v : Bool) :=
  header f ++ [true,true,false,b,true,b,b,false,w,u,v]

def signal (f : Op) (b k u v : Bool) :=
  front (header f ++ [true,true,false,b,true,b,b,false]) ++ [k,u,v]

theorem headerLength (f : Op) : (header f).length=13 := by
  unfold header
  cases f false false <;> cases f false true <;> cases f true false <;>
    cases f true true <;> rfl

private theorem headTail (l : List Bool) (a b x y z : Bool) :
    front (l ++ [a,b,x,y,z])=
      front (l ++ [a,b]) ++ [a ^^ (b || x), b ^^ (x || y), x ^^ (y || z)] := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rcases l with _|⟨q,_|⟨r,l⟩⟩
    · rfl
    · rfl
    simp only [List.cons_append,front] at ih ⊢
    exact congrArg (List.cons _) ih

theorem firstWrite (f : Op) (b w u v : Bool) :
    front (packet f b w u v)=signal f b (b ^^ w) (w || u) (w ^^ (u || v)) := by
  have q := headTail (header f ++ [true,true,false,b,true,b]) b false w u v
  simp only [packet,signal,List.append_assoc,List.cons_append,List.nil_append,
    Bool.false_or,Bool.false_xor] at q ⊢
  exact q

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary
