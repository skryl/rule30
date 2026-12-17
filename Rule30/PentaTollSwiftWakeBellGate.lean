import Rule30.PentaTollSwiftWakeBellTable

/-!
The two literal inputs occupy sites 3 and 5 relative to the source.
Ten actual Rule 30 ticks produce A OR NOT B at ray 8, physical
site −2. The comparison stage optionally changes only this result.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell
open Carrier (ray Agree sample sample_eq)
open ZeroReturn.GrowingGate (ether patch)
set_option Elab.async false
set_option maxHeartbeats 3000000

def stage (a b f : Bool) : Row :=
  if f then invert (ray (patch a b) 10) 8 else ray (patch a b) 10

theorem patchWest (a b : Bool) : Agree 0 (patch a b) ether := by
  intro i l
  rw [patch,if_neg (by omega),if_neg (by omega)]

theorem original (a b : Bool) :
    Agree 7 (ray (patch a b) 10) ether ∧ ray (patch a b) 10 8=gate a b := by
  refine ⟨fun i l => ?_,tenGate a b⟩
  by_cases c : i≤0
  · rw [(patchWest a b).after 10 i c,rest (show 10%5=0 by decide)]
  exact tenLow a b i (by omega) l

theorem isolated (a b : Bool) :
    stage a b true 8≠stage a b false 8 ∧ ∀ i,i≠8 → stage a b true i=stage a b false i :=
  ⟨(single (ray (patch a b) 10) 8).1.1,(single (ray (patch a b) 10) 8).2⟩

theorem low (a b f : Bool) :
    Agree 7 (stage a b f) ether ∧ stage a b f 8=(gate a b ^^ f) := by
  obtain ⟨l,c⟩ := original a b
  cases f
  · exact ⟨l,by simp [stage,c]⟩
  refine ⟨fun i r => ?_,?_⟩
  · exact ((isolated a b).2 i (by omega)).trans (l i r)
  simp [stage,invert,c]

theorem fast {a b f : Bool} (v : (gate a b ^^ f)=false) : Launch (stage a b f) 8 0 := by
  obtain ⟨q,z⟩ := low a b f
  refine ⟨fun i r => q i (by omega),by decide,by decide,?_,?_⟩
  · rw [origin,show (↑(8:Nat):Int)-1=7 by decide];exact q
  rw [origin,show (↑(8:Nat):Int)=8 by decide,z,v]

theorem slow (b : Bool) : Launch (stage true b false) 16 10 := by
  have g : ZeroReturn.GrowingGate.Input (patch true b) true b := fun _ _ => rfl
  obtain ⟨q,z⟩ := ZeroReturn.GrowingGate.bypass g
  have west := (low true b false).1
  have align : ray (stage true b false) 10=ray (patch true b) 20 :=
    (Carrier.add _ 10 10).symm
  refine ⟨fun i r => west i (by omega),by decide,by decide,?_,?_⟩
  · rw [align,show (↑(16:Nat):Int)-1=15 by decide];exact q
  rw [align];exact z

theorem quiet : stage false false false=ether := by
  have eq : patch false false=ether := by
    funext i
    rw [patch]
    split
    next e => rw [e];rfl
    split
    next e => rw [e];rfl
    rfl
  rw [stage,if_neg (by decide),eq,rest (show 10%5=0 by decide)]

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell
