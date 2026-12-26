import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLogicLatch

/-! Ten turns restoring the encoded register for output 0. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio.Latch
open Bands
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 32000000

def dark1 : List Band :=
  [⟨87,0x8080200202000002008020000208008000800002820002000080220080080000800022000000020200800000020800000080000282002000008022008008008⟩]
theorem darkCheck1 : ok clear three dark1=true := by decide +kernel

def dark2 : List Band :=
  [⟨22,0x80008000800080000000800080008000800080000000000000008000800080008000800080000000000080000000800080008000000080000000800080008000⟩]
theorem darkCheck2 : ok dark1 six dark2=true := by decide +kernel

def dark3 : List Band :=
  [⟨207,0x4000000040000000400040000000004000000000400000004000400000000000400000004000000000004000400000400000000040000000400040004⟩]
theorem darkCheck3 : ok dark2 three dark3=true := by decide +kernel

def dark4 : List Band :=
  [⟨190,0x480840004008080008000800400800000808400008000000080048004000000048080000400800000000480000000000000840000800000000004000400000⟩]
theorem darkCheck4 : ok dark3 six dark4=true := by decide +kernel

def dark5 : List Band :=
  [⟨87,0x8000822220000020000002002000200280008002202000000020802020000002802002200000200000008000200000228000a002002000000020802000000000⟩]
theorem darkCheck5 : ok dark4 three dark5=true := by decide +kernel

def dark6 : List Band :=
  [⟨22,0x80008000800000000000800080000000800080000000800000008000800080008000800080000000000080000000000000008000000080000000800080008000⟩]
theorem darkCheck6 : ok dark5 six dark6=true := by decide +kernel

def dark7 : List Band :=
  [⟨207,0x4000000040000000400040000000004000000000400000004000400000000000400000004000000000004000400000400000000040000000400040004⟩]
theorem darkCheck7 : ok dark6 three dark7=true := by decide +kernel

def dark8 : List Band :=
  [⟨190,0x480840004008080008000800400800000808400008000000080048004000000048080000400800000000480000000000000840000800000000004000400000⟩]
theorem darkCheck8 : ok dark7 six dark8=true := by decide +kernel

def dark9 : List Band :=
  [⟨87,0x8000822220000020000002002000200280008002202000000020802020000002802002200000200000008000200000228000a002002000000020802000000000⟩]
theorem darkCheck9 : ok dark8 three dark9=true := by decide +kernel

theorem darkCheck10 : ok dark9 six [c]=true := by decide +kernel

theorem darkRun {w : Nat} (h : Live clear w) : Live [c] (compute back w) := by
  have h1 := Bands.advance darkCheck1 h
  have h2 := Bands.advance darkCheck2 h1
  have h3 := Bands.advance darkCheck3 h2
  have h4 := Bands.advance darkCheck4 h3
  have h5 := Bands.advance darkCheck5 h4
  have h6 := Bands.advance darkCheck6 h5
  have h7 := Bands.advance darkCheck7 h6
  have h8 := Bands.advance darkCheck8 h7
  have h9 := Bands.advance darkCheck9 h8
  have h10 := Bands.advance darkCheck10 h9
  exact h10

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio.Latch
