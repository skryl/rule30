import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTagReturnNeedle

/-!
One bounded periodic stride change serves both probes. Contact gives
the start of the word and subsequent samples are thirty ticks apart
on the same ray. All paths lie within the Rule 30 light cone.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Tag

namespace Return
open Flow

namespace Needle
open Flow.Paths

variable {D G : Nat}

def carry (D k : Nat) := if k%D+1=D then 1 else 0

theorem jump (d : 0<D) (k : Nat) : (k+1)/D=k/D+carry D k := by
  have a : k+1=k%D+1+D*(k/D) := by
    have e := Nat.mod_add_div k D;omega
  rw [a,Nat.add_mul_div_left _ _ d,carry]
  split
  · rename_i h
    rw [h,Nat.div_self d];omega
  have u := Nat.mod_lt k d
  rw [Nat.div_eq_of_lt (by omega)];omega

theorem gateStride (d : 0<D) (G k : Nat) :
    gate G D (k+1)=Flow.Paths.join (gate G D k) (stamp G 1 (2*G+carry D k)) := by
  rw [gate,gate,sum,Nat.mul_succ,jump d]
  congr 1;omega

theorem markerStride (d : 0<D) (G k : Nat) :
    marker G D (k+1)=Flow.Paths.join (marker G D k)
      (stamp G (1+2*D*carry D k) (2*G+G*(2*D*carry D k))) := by
  rw [marker,marker,enterSum,jump d,Nat.mul_add (2*D),
    show k+1+(2*D*(k/D)+2*D*carry D k)=k+2*D*(k/D)+(1+2*D*carry D k) by omega,
    Nat.mul_succ G,Nat.mul_add G (k+_),Nat.mul_add G 1,Nat.mul_one]
  congr 1;omega

theorem bounded (G D : Nat) :
    localStep (hop G) ∧ localStep (marker G D 0) ∧
    localStep (stamp G (2*D) (G*(2*D)-1)) ∧
    ∀k,localStep (stamp G 1 (2*G+carry D k)) ∧
      localStep (stamp G (1+2*D*carry D k) (2*G+G*(2*D*carry D k))) := by
  refine ⟨?_,?_,localStamp ..,fun _ => ⟨localStamp ..,localStamp ..⟩⟩
  · dsimp only [localStep,hop];omega
  simp only [marker,entry,stamp,slab,Flow.Paths.join,localStep,Nat.zero_div,Nat.mul_zero]
  omega

def spot (G D k a : Nat) := Flow.Paths.join (marker G D k) (30*a,0)

theorem follow (G D k a : Nat) :
    spot G D k (a+1)=Flow.Paths.join (spot G D k a) (30,0) := by
  dsimp only [spot,Flow.Paths.join]
  apply Prod.ext <;> dsimp <;> omega

theorem gateCell (x : Row) (G D k : Nat) :
    tap x (gate G D k)=Return.gate x 0 G D k := by
  dsimp only [tap,gate,stamp,Return.gate,tick]
  congr 1 <;> omega

theorem wordCell (x : Row) (p : CTS.Program) (G k a : Nat) :
    tap x (spot G (radix p) k a)=word x p 0 G k a := by
  dsimp only [tap,spot,marker,entry,slab,stamp,Flow.Paths.join,word,read,date,wait,width]
  congr 1 <;> omega

def scans (x : Row) (G D k m n a : Nat) :=
  (∀i<k,tap x (gate G D i)=true) ∧ tap x (gate G D k)=false ∧
  2*D≤k ∧ arm G D k n=marker G D m ∧
  (∀i<a,tap x (spot G D m i)=true) ∧ tap x (spot G D m a)=false

theorem matchMarks (x : Row) (p : CTS.Program) (h : 0<G) (k m n a : Nat) :
    scans x G (radix p) k m n a ↔ m=k ∧ n=k/radix p ∧ Marks x p G k a := by
  have d : 0<radix p := by have e := p.positive;unfold radix;omega
  rw [scans,contact h d]
  constructor
  · rintro ⟨u,t,z,⟨rfl,rfl⟩,b,c⟩
    refine ⟨rfl,rfl,?_⟩
    simp only [gateCell,wordCell] at u t b c
    exact ⟨⟨u,t⟩,z,b,c⟩
  rintro ⟨rfl,rfl,⟨u,t⟩,z,b,c⟩
  simp only [gateCell,wordCell]
  exact ⟨u,t,z,by simp,b,c⟩

end Needle

end Return

end Tag

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
