import Rule30.ForwardLoomBobbinSwitchPacket

/-! A single X/Y operand and a fixed X generate the two histories.
After seven sweeps both alternatives reach cursor two with only
the selected key left. One further sweep supplies its destination. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Switch
open Action (act below)
open Release (data)
set_option Elab.async false

def decoder : Decoder := ⟨path,fun _=>2,packet,87,limits,packetAt⟩
def program := decoder.program
def bound := decoder.bound
def trigger (u : Tape) (b : Bool) : State := ⟨0,[3]++u++[data b,1,3,3,3,3]⟩

theorem codeSize (s t : State) :
    Passive (program s t) ∧ (program s t).length≤bound s t := decoder.codeSize s t

theorem select (s t : State) (b : Bool) :
    Holds (path b) (program s t) (Exact.key 2 (if b then t else s)) := decoder.select s t b

theorem controls (b : Bool) :
    act [3] (arriving b)=path b ∧ below [3] (arriving b)=[] ∧
    0::act [data b,1,3,3,3,3] (path b)=arriving b++[2] ∧
    below [data b,1,3,3,3,3] (path b)=[] := by
  decide +revert +kernel

theorem route (u v : Tape) (b : Bool) (h : Holds (path b) u v) :
    turns (trigger u b) 7=⟨2,v⟩ := by
  obtain ⟨p,q,r,f⟩ := controls b
  have x : act ([3]++u) (arriving b)=path b := by rw [Action.append,p,h.1]
  have y := Scale.joined x r
  rw [Action.below.product,p,q,h.2,f,List.append_nil,
    show (arriving b).length=7 by cases b <;> rfl] at y
  exact y

theorem decode (s t : State) (b : Bool) :
    turns (trigger (program s t) b) 8=if b then t else s := by
  rw [turns,route _ _ b (select s t b)]
  exact Exact.unlock _ _

end Rule30.ForwardLoom.Bobbin.Fifo.Switch
