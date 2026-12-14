import Rule30.TwinRelaySymbol

namespace Rule30.Twin.Loop
open RingScan RingScan.Carry

theorem sync (v : Bool) (q : Triple) : walks q (label v) 25=bridge := by
  rcases q with ⟨x,y,z⟩
  cases v <;> cases x <;> cases y <;> cases z <;> decide

end Rule30.Twin.Loop
