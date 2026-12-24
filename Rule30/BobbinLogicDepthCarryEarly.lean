import Rule30.BobbinLogicDepthCarryTrace

/-! At every generated depth the first write is strictly earlier than the next epoch. The argument uses a persistent site near the western light front. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use.Carry
open Carrier (ray)
open Range (Admits Pulse Inputs)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

/-- The first two rays stay high. The third stays low after the
first tick, so in any three successive ticks the fifth ray becomes
high and remains high. -/
theorem high (a b : Bool) (t : Nat) (h : 3≤t) :
    ray (program a b) t (-22)=true := by
  have zero (u : Nat) : ray (program a b) (u+1) (-24)=false := by
    rw [Carrier.advance,show (-24:Int)-2= -26 by decide,show (-24:Int)-1= -25 by decide,
      (trace a b u).1,(trace a b u).2]
    simp [localRule]
  obtain ⟨m,f⟩ := Nat.exists_eq_add_of_le h
  rw [show t=m+1+1+1 by omega,Carrier.advance,
    show (-22:Int)-2= -24 by decide,show (-22:Int)-1= -23 by decide,zero,
    Carrier.advance _ (m+1) (-23),show (-23:Int)-2= -25 by decide,
    show (-23:Int)-1= -24 by decide,(trace a b _).2,zero,
    Carrier.advance _ (m+1) (-22),show (-22:Int)-2= -24 by decide,
    show (-22:Int)-1= -23 by decide,zero]
  cases ray (program a b) (m+1) (-23) <;> simp [localRule]

theorem earlierThan {a b : Bool} {p d : Nat} (r : Record (program a b) p d) (l : 3≤p) :
    lag d+1<p := by
  by_cases h : d≤2*p-4
  · unfold lag;omega
  have z := r.still (atDepth (2*p-4)) (by unfold atDepth;omega)
  rw [Bridge.east,Order.shift,show 2*↑p+atDepth (2*p-4)= -22 by unfold atDepth;omega,
    high _ _ _ l,Depth.west _ _ _ (by unfold atDepth;omega)] at z
  contradiction

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use.Carry
