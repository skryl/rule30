import Rule30.QuickStopChordHigh9

namespace Rule30.Quick.Stop.Free.Port.Chord
set_option maxHeartbeats 60000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 16384

theorem checked (b : Bool) (i : Nat) (h : i<total b) : OK b i=true := by
  cases b
  · change i<63 at h
    by_cases h0 : i<16
    · exact checkLow1 i (by omega) h0
    by_cases h16 : i<32
    · exact checkLow2 i (by omega) h16
    by_cases h32 : i<44
    · exact checkLow3 i (by omega) h32
    by_cases h44 : i<52
    · exact checkLow4 i (by omega) h44
    by_cases h52 : i<57
    · exact checkLow5 i (by omega) h52
    by_cases h57 : i<61
    · exact checkLow6 i (by omega) h57
    by_cases h61 : i<63
    · exact checkLow7 i (by omega) h61
    omega
  · change i<67 at h
    by_cases h0 : i<16
    · exact checkHigh1 i (by omega) h0
    by_cases h16 : i<32
    · exact checkHigh2 i (by omega) h16
    by_cases h32 : i<44
    · exact checkHigh3 i (by omega) h32
    by_cases h44 : i<52
    · exact checkHigh4 i (by omega) h44
    by_cases h52 : i<57
    · exact checkHigh5 i (by omega) h52
    by_cases h57 : i<60
    · exact checkHigh6 i (by omega) h57
    by_cases h60 : i<63
    · exact checkHigh7 i (by omega) h60
    by_cases h63 : i<66
    · exact checkHigh8 i (by omega) h63
    by_cases h66 : i<67
    · exact checkHigh9 i (by omega) h66
    omega

end Rule30.Quick.Stop.Free.Port.Chord
