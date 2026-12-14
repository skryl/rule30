import Rule30.QuickLibraryChainEncoding

/-!
The empty input supplies a concrete variable-timing instruction.
A write to ray 16 determines whether the lower gate has one or two
ticks of delay and whether its second write uses the new command.
Each branch has all four combinations of the next two raw bits.
-/
namespace Rule30.Quick.Seven.Library.Chain.Switch
open Braid Packet

set_option maxRecDepth 10000
set_option maxHeartbeats 1400000

def word (t : Nat) := Packet.evolve (Braid.launch false) t

theorem bit (t i : Nat) : moving base t (↑i)=(word t).testBit i := by
  have a : Steer.Motor.Above base 0 (Braid.launch false) := Pulse.seed_data _ _
  rw [moving,show (↑i:Int)+↑t=0+↑t+↑i by omega]
  exact a.after t i

private theorem location (e r : Nat)
    (h : ((word 0 ^^^ word (span e)) >>> r)=1) : ray base e=↑r := by
  have f (i : Nat) :
      (moving base 0 (↑(r+i:Nat)) ^^ moving base (span e) (↑(r+i:Nat)))=
        Nat.testBit 1 i := by
    rw [bit,bit,←h,Nat.testBit_shiftRight,Nat.testBit_xor]
  apply Rightmost.unique (available e)
  constructor
  · have a := f 0
    rw [moving_zero,Nat.add_zero] at a
    intro v
    rw [v,Bool.xor_self] at a
    contradiction
  intro i hi
  have a := f (i-↑r).toNat
  have z : Nat.testBit 1 (i-↑r).toNat=false := by
    apply Nat.testBit_lt_two_pow
    exact Nat.lt_of_lt_of_le (by decide : 1<2^1) (Nat.pow_le_pow_right (by decide) (by omega))
  rw [moving_zero,show (↑(r+(i-↑r).toNat:Nat):Int)=i by omega,z] at a
  cases u : base i <;> cases v : moving base (span e) i <;> simp [u,v] at a ⊢

theorem r0 : ray base 0=17 := location 0 17 (by decide +kernel)
theorem r1 : ray base 1=16 := location 1 16 (by decide +kernel)
theorem r2 : ray base 2=14 := location 2 14 (by decide +kernel)
theorem r3 : ray base 3=10 := location 3 10 (by decide +kernel)

private def pulse (s t : Nat) := (word t).testBit (s+1)

private def command (s t : Nat) := pulse s t || (word t).testBit (s+2)

private def inspect (p r s b : Nat) : Plan :=
  let d := seek (fun i => command s (b+i) != command s (p+(b+i))) p
  ⟨d,(word b).testBit r ^^ command s (b+d),pulse s (b+d) || pulse s (p+(b+d))⟩

private theorem table (p r s b : Nat) : plan base p (↑r) (↑s) b=inspect p r s b := by
  have n (t : Nat) : near base (↑s) t=pulse s t := by
    rw [near,pulse,←bit,show (↑(s+1:Nat):Int)=↑s+1 by omega]
  have c (t : Nat) : mask base (↑s) t=command s t := by
    rw [mask,n,command,←bit,show (↑(s+2:Nat):Int)=↑s+2 by omega]
  have u : differs base p (↑s) b=(fun i => command s (b+i) != command s (p+(b+i))) := by
    funext i
    rw [differs,c,c]
  simp only [plan,inspect,u,c,n,bit]

def relay : Stage := ⟨1,193⟩

def choose (q : Bool) : Stage := ⟨2,if q then 578 else 194⟩

theorem root_rule : root.rule base=⟨0,false,true⟩ := by
  change plan base 192 (ray base 0) (ray base 1) 0=_
  rw [r0,r1]
  exact (table 192 17 16 0).trans (by decide +kernel)

theorem relay_rule : relay.rule base=⟨0,false,false⟩ := by
  change plan base 384 (ray base 1) (ray base 2) 193=_
  rw [r1,r2]
  exact (table 384 16 14 193).trans (by decide +kernel)

theorem chosen_rule (q : Bool) :
    (choose q).rule base=⟨if q then 1 else 2,true,q⟩ := by
  change plan base 768 (ray base 2) (ray base 3) (if q then 578 else 194)=_
  rw [r2,r3]
  cases q
  · exact (table 768 14 10 194).trans (by decide +kernel)
  exact (table 768 14 10 578).trans (by decide +kernel)

theorem root_zero : root.read base 0=false := by
  change moving base 0 (ray base 0)=false
  rw [r0]
  exact (bit 0 17).trans (by decide +kernel)

theorem relay_zero : relay.read base 0=false := by
  change moving base 193 (ray base 1)=false
  rw [r1]
  exact (bit 193 16).trans (by decide +kernel)

theorem first : root.child base true=relay := by
  rw [Stage.child,root_rule,Stage.phase,root_zero]
  rfl

theorem selected (q : Bool) : relay.child base q=choose q := by
  rw [Stage.child,relay_rule,Stage.phase,relay_zero]
  cases q <;> rfl

end Rule30.Quick.Seven.Library.Chain.Switch
