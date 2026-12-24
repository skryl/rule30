import Rule30.CouplerStripeBridgePhase
import Rule30.CouplerStripeBridgeRepair

/-! The strand calculation and both repairs are on a single
unmodified orbit with unbounded later physical spacing changes. -/
namespace Rule30.WriteChain.Bridge
open Strip (stripe high low alternating)
open Halo (Start Rim Near Mark Span)
open Abacus
open Forge (focus)
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def base (n b : Nat) := epoch n+b
def field (n a b : Nat) := focus (Forge.prepared n a b) b

theorem active (n a b : Nat) : Track (field n a b) n (base n b+a) := by
  rw [base,show epoch n+b+a=epoch n+(a+b) by omega]
  exact atContact (Forge.fromRegister n a b).1

theorem warm {k n : Nat} (b : Nat) (l : k<width n) : Counter.ready k≤base n b := by
  have := bounds n
  have := (embedded l).2
  unfold base;omega

theorem atGate {k n : Nat} (a b : Nat) (l : k<width n) :
    let y := field n a b
    Write y (base n b+a) k ∧ before y k=gate (base n b) k (record y k) ∧
    result y k=(gate (base n b) k (record y k) ^^ pin y k) := by
  let y := field n a b
  have h := active n a b
  have u := h.write l
  have v : before y k=gate (base n b) k (record y k) := by
    rw [h.record (Nat.le_of_lt l),readGate (warm b l),u.old]
  refine ⟨u,v,?_⟩
  rw [←v]
  exact u.pass.2.1

theorem realize {k n : Nat} (b : Nat) (l : k<width n) (w : List Bool)
    (q : w.length=k) (c : Bool) :
    ∃a<2^(k+1),let y := field n a b
      record y k=w ∧ pin y k=c ∧ before y k=gate (base n b) k w ∧
      result y k=(gate (base n b) k w ^^ c) := by
  obtain ⟨a,p,g,u⟩ := choosePin w c (warm b l) q
  have h := active n a b
  have e := (h.record (Nat.le_of_lt l)).trans g
  have f := ((h.write l).incoming).trans u
  obtain ⟨_,v,z⟩ := atGate a b l
  rw [e] at v z
  rw [f] at z
  exact ⟨a,p,e,f,v,z⟩

theorem circuit (n a b : Nat) :
    let x := Forge.prepared n a b
    let y := field n a b
    Run x n a b ∧ Forge.Ongoing x ∧ Uses y ∧
      choose (epoch n) (record y (width n)) (width n)=(a+b)%modulus n ∧
      ∀k<width n,Pass y k ∧ before y k=gate (base n b) k (record y k) ∧
        RawCounter.mixed k (gate (base n b) k)=true := by
  obtain ⟨h,_,z,t⟩ := Forge.fromRegister n a b
  refine ⟨z,t,controls h,recover h,?_⟩
  intro k l
  obtain ⟨w,v,_⟩ := atGate a b l
  exact ⟨w.pass,v,odd (warm b l)⟩

end Rule30.WriteChain.Bridge
