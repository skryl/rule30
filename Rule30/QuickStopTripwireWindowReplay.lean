import Rule30.QuickStopTripwireWindowRelease

/-! The long trajectory and the single effective relay. -/
namespace Rule30.Quick.Stop.Free.Tripwire.Window

set_option maxRecDepth 55000
set_option maxHeartbeats 120000000
set_option Elab.async false

theorem longCheck :
    sample%2^31=0x2432328e ∧ check 345 sample=true ∧
    drive (east sample 345)=.ten := by
  decide +kernel

theorem relayCheck (w : Data) (b : Bool) :
    check 9 (force w b)=true ∧
    2*(east (force w b) 9%2^30)+1=(if b then packet 0 else normal) := by
  rcases w with ⟨c,d,e⟩
  cases c <;> cases d <;> cases e <;> cases b <;> decide +kernel

end Rule30.Quick.Stop.Free.Tripwire.Window
