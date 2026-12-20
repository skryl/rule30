import Rule30.BobbinRelayRailTwinStageLatch

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Latch
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000


/-! The changed 33 rays put the rear into the existing high-marker
path one pulse ahead. The remaining 2899 rays use its old certificate. -/
def afterPulse := digits "212212002120020"
def afterTrailer := digits "21221200212002210202000221"
def rest := BackHigh.route.drop 3

theorem rearStart : checkFor lastFive 33 special
    (train afterPulse afterTrailer 1) 3 active=true := by decide +kernel

private theorem later : accepts pulse (Stage.rear true) rest
    (special >>> 33) afterPulse afterTrailer=true := by
  have h := BackHigh.checked
  change accepts _ _ (⟨3,digits "021221200212002",0,digits "02122120021212210221022"⟩ ::
    ⟨27,digits "202121212102120",0,digits "2021212121021222210221022"⟩ ::
    ⟨3,afterPulse,0,afterTrailer⟩ :: rest) _ _ _=true at h
  rw [accepts,Bool.and_eq_true,accepts,Bool.and_eq_true,accepts,Bool.and_eq_true] at h
  exact h.2.2.2

theorem passSpecial {x : Tape} {n : Nat} (h : At x n active)
    (w : Window x n 2932 special.testBit) :
    At x (n+2932) (train pulse (Stage.rear true) 24) := by
  have z := soundFor lastFive_ok h (fun i l => w i (by omega)) rearStart
  have s : Window x (n+33) 2899 (special >>> 33).testBit := by
    intro i l
    rw [Nat.add_assoc,w _ (by omega),Nat.testBit_shiftRight]
  exact verified later z s

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Latch
