import Rule30.BobbinRelayRailTwentyThreeStrikeInstruction

/-! Each parity of the untriggered primary ray shows all eight three-tick words. A dyadic return of the earlier circuit steps through all 23 phases of the appropriate parity. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def pattern (t : Nat) := reference (Watch.state false (t%46)) 0

def target : Bool → Bool → Bool → Bool → Nat
  | false,false,false,false => 26
  | false,false,false,true => 12
  | false,false,true,false => 0
  | false,false,true,true => 2
  | false,true,false,false => 10
  | false,true,false,true => 14
  | false,true,true,false => 4
  | false,true,true,true => 34
  | true,false,false,false => 11
  | true,false,false,true => 17
  | true,false,true,false => 13
  | true,false,true,true => 33
  | true,true,false,false => 25
  | true,true,false,true => 1
  | true,true,true,false => 9
  | true,true,true,true => 3

set_option maxHeartbeats 6000000 in
theorem triples (b x y z : Bool) :
    let r := target b x y z
    r<46 ∧ r%2=b.toNat ∧ pattern r=x ∧ pattern (r+1)=y ∧ pattern (r+2)=z := by
  revert b x y z
  decide +kernel

theorem phaseAt (a : Data) (i t : Nat) :
    sample (idle a) i t 0=(a i ^^ pattern t) := by
  have w : Watch.state false (t%46)=Watch.state false t := by
    simp only [Watch.state,phase,show (t%46)/23%2=t/23%2 by omega,
      show (t%46)%23=t%23 by omega]
  rw [nominal _ _ _ 0 (by decide) (by decide),pattern,w,Watch.state,Watch.state,
    (primary _ _).1,(primary (phase false _) _).1,phase,phase]
  exact (show ∀p q r : Bool, ((p ^^ q) ^^ r)=(p ^^ ((false ^^ q) ^^ r)) by decide) _ _ _

theorem residue24 (i : Nat) : Reset.duration 0 i%46=24 := by
  have w := ArrayBit.residue (Reset.bound 0 i)
  have e : ArrayBit.period (Reset.bound 0 i)%2=0 := by
    unfold ArrayBit.period
    rw [show 11*Reset.bound 0 i=11*Reset.bound 0 i-1+1 by unfold Reset.bound;omega,
        Nat.pow_succ]
    omega
  unfold Reset.duration
  omega

def seek (t : Nat) (x y z : Bool) :=
  (target (t%2==1) x y z+23-t%23)%23

theorem align (i t : Nat) (x y z : Bool) :
    let m := seek t x y z
    let v := t+Reset.duration 0 i*m
    m<23 ∧ pattern v=x ∧ pattern (v+1)=y ∧ pattern (v+2)=z := by
  let b := t%2==1
  let r := target b x y z
  let m := seek t x y z
  obtain ⟨l,c,p,q,h⟩ := triples b x y z
  have d : b.toNat=t%2 := by
    rcases show t%2=0 ∨ t%2=1 by omega with e|e <;> unfold b <;> rw [e] <;> rfl
  have e : (t+Reset.duration 0 i*m)%46=r := by
    rw [Nat.add_mod,Nat.mul_mod,residue24]
    change (t%46+(24*(m%46))%46)%46=r
    have em : m=(r+23-t%23)%23 := rfl
    change r%2=b.toNat at c
    change r<46 at l
    omega
  have a (k : Nat) : pattern (t+Reset.duration 0 i*m+k)=pattern (r+k) := by
    unfold pattern
    rw [Nat.add_mod _ k,e,show (r+k)%46=(r%46+k%46)%46 by rw [←Nat.add_mod],
      Nat.mod_eq_of_lt (show r<46 from l)]
  exact ⟨Nat.mod_lt _ (by decide), (a 0).trans p, (a 1).trans q, (a 2).trans h⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
