import Rule30.BobbinLogicReturnChannelOrbit

/-! The width bounds are attained by unmodified letters of the
five-rule source. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Channel
open Action (act)
set_option Elab.async false

def oneCode : List Tape := [[0],[1],[2],[3],[4]]
def twoCode : List Tape := cells.map fun t => [t.1,t.2]

theorem rotate : holds oneCode [3] := by
  intro s h
  simp [oneCode] at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;> decide

theorem includesTwo (p q : Digit) : [p,q]∈twoCode := by decide +revert +kernel

theorem preserves (u : Tape) : holds twoCode u := by
  intro s h
  obtain ⟨⟨p,q⟩,_,rfl⟩ := List.mem_map.mp h
  obtain ⟨i,j,r⟩ := two (s:=act u [p,q]) (Action.length ..)
  rw [r]
  exact includesTwo ..

theorem fiveEnough :
    oneCode.length=5 ∧ holds oneCode [3] ∧ [0]∈oneCode ∧ act [3] [0]≠[0] :=
  ⟨rfl,rotate,by decide,by decide⟩

theorem twentyFiveEnough :
    twoCode.length=25 ∧ holds twoCode [3] ∧ holds twoCode [0] ∧ [2,0]∈twoCode ∧
      act ([3]++[0]) [2,0]≠act ([0]++[3]) [2,0] :=
  ⟨rfl,preserves _,preserves _,includesTwo ..,by decide⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Channel
