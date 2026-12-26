import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetScript

/-!
The two fixed lanes form the low and high digits of a physical binary increment.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def number (b w : Bool) := b.toNat + 2*w.toNat

def value (x : Row) (o d : Int) (t : Nat) :=
  number (rail x o t (d+3)) (rail x o t (d+8))

def Fired (x : Row) (o d : Int) (t : Nat) (b w : Bool) :=
  rail x o t (d+3)=b ∧ rail x o t (d+6)=b ∧
    rail x o t (d+7)=false ∧ rail x o t (d+8)=w ∧
    rail x o (t+1) (d+3)=(!b) ∧ rail x o (t+1) (d+8)=(b ^^ w)

variable {x : Row} {o d : Int} {t s k : Nat} {b w : Bool}

theorem fire (h : cells x o d t=loaded b w) : Fired x o d t b w := by
  obtain ⟨a,c,g,e,p⟩ := write h
  refine ⟨a,c,g,e,?_,p⟩
  have v := congrArg Rack.face h
  change block x o d t=home b at v
  have u := nextBlock x o d t
  rw [v] at u
  exact (congrArg Block.y u).trans (by
    change (true ^^ (false || b))=(!b)
    rw [Bool.false_or,Bool.true_xor])

theorem plus (b w : Bool) :
    number (!b) (b ^^ w)=(number b w+1)%4 := by
  cases b <;> cases w <;> rfl

theorem binary (h : Fired x o d t b w) :
    value x o d t=number b w ∧ value x o d (t+1)=(number b w+1)%4 := by
  unfold value
  rw [h.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2,plus]
  exact ⟨rfl,rfl⟩

theorem digits (b w : Bool) (i : Nat) :
    ∃c g,cycle i b w=loaded c g ∧ number c g=(number b w+i)%4 := by
  induction i generalizing b w with
  | zero =>
    refine ⟨b,w,rfl,?_⟩
    cases b <;> cases w <;> rfl
  | succ i ih =>
    obtain ⟨c,g,v,a⟩ := ih (!b) (b ^^ w)
    refine ⟨c,g,v,?_⟩
    rw [a,plus,Nat.mod_add_mod,show number b w+1+i=number b w+(i+1) by omega]

/-- Even the last update after the driven interval is a full increment.
    It uses no hypothesis on the following command pair. -/
theorem tally (a : ∀i≤k,cells x o d (t+i)=cycle i b w) :
    ∀i≤k+1,value x o d (t+i)=(number b w+i)%4 := by
  intro i l
  cases i with
  | zero =>
    have p := (binary (fire (b:=b) (w:=w) (a 0 (by omega)))).1
    rw [p]
    cases b <;> cases w <;> rfl
  | succ i =>
    obtain ⟨c,g,v,h⟩ := digits b w i
    have p := (binary (fire ((a i (by omega)).trans v))).2
    rw [show t+(i+1)=t+i+1 by omega,p,h,Nat.mod_add_mod,Nat.add_assoc]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target
