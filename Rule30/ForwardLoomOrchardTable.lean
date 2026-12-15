import Rule30.ForwardLoomOrchardTime

/-! A complete table of the two paths. The entries with
coefficient three replace each triple of repeated tokens by
one output token. Each entry checks only two finite words. -/
namespace Rule30.ForwardLoom.Orchard

theorem live0 (n : Nat) :
    sweep (segment 0 "011" "011011110" n)=
      segment 0 "010" "010010101" n := by
  unfold segment
  apply stride <;> decide +kernel

theorem live1 (n : Nat) :
    sweep (segment 0 "010" "010010101" n)=
      segment 0 "01" "010110" n := by
  unfold segment
  apply stride <;> decide +kernel

theorem live2 (n : Nat) :
    sweep (segment 0 "01" "010110" n)=
      segment 2 "01" "101" n := by
  unfold segment
  apply stride <;> decide +kernel

theorem live3 (n : Nat) :
    sweep (segment 2 "01" "101" n)=
      segment 1 "1" "011" n := by
  unfold segment
  apply stride <;> decide +kernel

theorem live4 (n : Nat) :
    sweep (segment 1 "1" "011" n)=
      segment 2 "01" "101" n := by
  unfold segment
  apply stride <;> decide +kernel

theorem drain0 (n : Nat) :
    sweep (segment 0 "101" "011011110" n)=
      segment 0 "10" "010010101" n := by
  unfold segment
  apply stride <;> decide +kernel

theorem drain1 (n : Nat) :
    sweep (segment 0 "10" "010010101" n)=
      segment 2 "1" "11001" n := by
  unfold segment
  apply stride <;> decide +kernel

theorem drain2 (n : Nat) :
    sweep (segment 2 "1" "11001" (3*n))=
      segment 0 "0" "101010110100" n := by
  unfold segment
  apply divide <;> decide +kernel

theorem drain3 (n : Nat) :
    sweep (segment 0 "0" "101010110100" n)=
      segment 1 "" "011001001" n := by
  unfold segment
  apply stride <;> decide +kernel

theorem drain4 (n : Nat) :
    sweep (segment 1 "" "011001001" n)=
      segment 1 "" "0111" n := by
  unfold segment
  apply stride <;> decide +kernel

theorem drain5 (n : Nat) :
    sweep (segment 1 "" "0111" (3*n))=
      segment 1 "" "010110100101" n := by
  unfold segment
  apply divide <;> decide +kernel

theorem drain6 (n : Nat) :
    sweep (segment 1 "" "010110100101" n)=
      segment 1 "" "001001011" n := by
  unfold segment
  apply stride <;> decide +kernel

theorem drain7 (n : Nat) :
    sweep (segment 1 "" "001001011" n)=
      segment 1 "" "1101" n := by
  unfold segment
  apply stride <;> decide +kernel

theorem drain8 (n : Nat) :
    sweep (segment 1 "" "1101" (3*n))=
      segment 1 "" "010010101011" n := by
  unfold segment
  apply divide <;> decide +kernel

theorem drain9 (n : Nat) :
    sweep (segment 1 "" "010010101011" n)=
      segment 1 "" "0001101" n := by
  unfold segment
  apply stride <;> decide +kernel

theorem drain10 (n : Nat) :
    sweep (segment 1 "" "0001101" (3*n))=
      segment 1 "" "010010101011" n := by
  unfold segment
  apply divide <;> decide +kernel

end Rule30.ForwardLoom.Orchard
