import Rule30.LampCourierPlan

/-!
Each calculation starts at tick zero. Keeping these checks separate
limits the amount of live data in the kernel.
-/
namespace Rule30.Quick.LampCourier
set_option Elab.async false
set_option maxHeartbeats 120000000
set_option maxRecDepth 30000

private theorem case0000 : finalBit false false false false=false := by decide +kernel
private theorem case0001 : finalBit false false false true=true := by decide +kernel
private theorem case0010 : finalBit false false true false=false := by decide +kernel
private theorem case0011 : finalBit false false true true=true := by decide +kernel
private theorem case0100 : finalBit false true false false=false := by decide +kernel
private theorem case0101 : finalBit false true false true=true := by decide +kernel
private theorem case0110 : finalBit false true true false=false := by decide +kernel
private theorem case0111 : finalBit false true true true=true := by decide +kernel
private theorem case1000 : finalBit true false false false=false := by decide +kernel
private theorem case1001 : finalBit true false false true=true := by decide +kernel
private theorem case1010 : finalBit true false true false=false := by decide +kernel
private theorem case1011 : finalBit true false true true=true := by decide +kernel
private theorem case1100 : finalBit true true false false=false := by decide +kernel
private theorem case1101 : finalBit true true false true=true := by decide +kernel
private theorem case1110 : finalBit true true true false=false := by decide +kernel
private theorem case1111 : finalBit true true true true=true := by decide +kernel

theorem complete (a b c d : Bool) : finalBit a b c d=d := by
  cases a <;> cases b <;> cases c <;> cases d
  · exact case0000
  · exact case0001
  · exact case0010
  · exact case0011
  · exact case0100
  · exact case0101
  · exact case0110
  · exact case0111
  · exact case1000
  · exact case1001
  · exact case1010
  · exact case1011
  · exact case1100
  · exact case1101
  · exact case1110
  · exact case1111

end Rule30.Quick.LampCourier
