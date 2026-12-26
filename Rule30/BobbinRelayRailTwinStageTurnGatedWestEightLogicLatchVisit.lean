import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLogicLatchRun

/-!
All four combinations of the old register bit and the generated
disjunction occur in five consecutive operations on a single row.
The tail afterwards is governed by the same infinite update law.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio.Latch
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 32000000

def signals (w k : Nat) := (pin w (16*k+6) 0,pin w (16*k+6) 8,pin w (16*k+6) 11)
def triple (w : Nat) := (w.testBit 0,w.testBit 8,w.testBit 11)

theorem mirror (w k : Nat) :
    signals w k=triple (sample (register w k)) := by
  simp only [signals,field,sampled,boundary,triple]

theorem armedStart : armed 41918 := by unfold armed Band.Holds; decide +kernel

theorem five :
    signals 41918 0=(true,false,true) ∧
    signals 41918 1=(false,true,false) ∧
    signals 41918 2=(true,false,false) ∧
    signals 41918 3=(false,false,false) ∧
    signals 41918 4=(false,false,true) := by
  simp only [mirror]
  decide +kernel

theorem complete (x d : Bool) :
    ∃k<5,pin 41918 (16*k) 3=x ∧
      (pin 41918 (16*k+6) 8 || pin 41918 (16*k+6) 11)=d ∧
      pin 41918 (16*(k+1)) 3=(!x && d) := by
  obtain ⟨p,q,r,s,_⟩ := five
  have h : ∃k<5, (signals 41918 k).1=x ∧
      ((signals 41918 k).2.1 || (signals 41918 k).2.2)=d := by
    cases x <;> cases d
    · exact ⟨3,by decide,by rw [s],by rw [s];decide⟩
    · exact ⟨1,by decide,by rw [q],by rw [q];decide⟩
    · exact ⟨2,by decide,by rw [r],by rw [r];decide⟩
    · exact ⟨0,by decide,by rw [p],by rw [p];decide⟩
  obtain ⟨k,l,a,b⟩ := h
  dsimp only [signals] at a b
  have f := autonomous armedStart k
  exact ⟨k,l,f.1.symm.trans a,b,by rw [f.2.2,f.2.1,action,a,b]⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio.Latch
