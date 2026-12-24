import Rule30.BobbinRelayRailTwinStageTurn

/-!
A NAND on the moving speed marker with any incoming pulse count.
The forward certificates consume no information following the marker.
All four cases add twelve periods.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 165000000

def bits : Bool → Nat
  | false => 0x30b0d7684d6d2c03bc4f57679407adc416014971a81bfa633bf1feb87cbddbee1df
  | true => 0x30b0d7684d6d2c03bc4f5767949eadc416014971a81bfa633bf1feb87cbddbee1df

private def stem0 : Forward.Track := [
  ⟨1, 2, digits "021221200212002", digits "202120202"⟩,
  ⟨7, 5, digits "212020212121210", digits "02021212202"⟩,
  ⟨1, 2, digits "002021221200212", digits "20212212122"⟩,
  ⟨25, 19, digits "120202121212102", digits "012201212"⟩,
  ⟨1, 2, digits "020212212002120", digits "20212002"⟩,
  ⟨7, 5, digits "102120202121212", digits "02021200212"⟩,
  ⟨1, 2, digits "120020212212002", digits "20212222012"⟩,
  ⟨25, 19, digits "021202021212121", digits "012200212212"⟩,
  ⟨1, 2, digits "200202122120021", digits "202120202122"⟩,
  ⟨7, 5, digits "121021202021212", digits "020212122020"⟩,
  ⟨1, 2, digits "021200202122120", digits "202122121222"⟩,
  ⟨25, 19, digits "210212020212121", digits "012201212"⟩,
  ⟨1, 2, digits "212002021221200", digits "20212002"⟩,
  ⟨25, 17, digits "102120202121212", digits "12121200012"⟩]

private def stem1 : Forward.Track := [
  ⟨1, 2, digits "021221200212002", digits "20212002"⟩,
  ⟨7, 5, digits "212020212121210", digits "02021200212"⟩,
  ⟨1, 2, digits "002021221200212", digits "20212222012"⟩,
  ⟨25, 19, digits "120202121212102", digits "012200212212"⟩,
  ⟨1, 2, digits "020212212002120", digits "202120202122"⟩,
  ⟨7, 5, digits "102120202121212", digits "020212122020"⟩,
  ⟨1, 2, digits "120020212212002", digits "202122121222"⟩,
  ⟨25, 19, digits "021202021212121", digits "012201212"⟩,
  ⟨1, 2, digits "200202122120021", digits "20212002"⟩,
  ⟨7, 5, digits "121021202021212", digits "02021200212"⟩,
  ⟨1, 2, digits "021200202122120", digits "20212222012"⟩,
  ⟨25, 19, digits "210212020212121", digits "012200212212"⟩,
  ⟨1, 2, digits "212002021221200", digits "202120202122"⟩,
  ⟨25, 17, digits "102120202121212", digits "121212001212"⟩]

private def path00 : Forward.Track := [
  ⟨1, 3, digits "120020212212002", digits "212000002"⟩,
  ⟨7, 6, digits "212102120202121", digits "0121202020"⟩,
  ⟨5, 3, digits "120202121212102", digits "120021220212"⟩,
  ⟨5, 6, digits "121212102120202", digits "20212202122"⟩,
  ⟨1, 2, digits "212002120020212", digits "122121221212"⟩,
  ⟨7, 8, digits "202121212102120", digits "0202020200"⟩,
  ⟨1, 2, digits "212212002120020", digits "2021212222"⟩,
  ⟨25, 19, digits "021212121021202", digits "0122001220"⟩,
  ⟨1, 2, digits "122120021200202", digits "2021212202"⟩,
  ⟨7, 5, digits "202021212121021", digits "02021201212"⟩,
  ⟨1, 2, digits "202122120021200", digits "2021222120"⟩,
  ⟨25, 19, digits "020212121210212", digits "012201212"⟩]

private def path10 : Forward.Track := [
  ⟨1, 3, digits "120020212212002", digits "21200002122"⟩,
  ⟨7, 6, digits "212102120202121", digits "012120200121"⟩,
  ⟨5, 3, digits "120202121212102", digits "120021220200"⟩,
  ⟨5, 6, digits "121212102120202", digits "2021220212"⟩,
  ⟨1, 2, digits "212002120020212", digits "1221212212"⟩,
  ⟨7, 8, digits "202121212102120", digits "020202020"⟩,
  ⟨1, 2, digits "212212002120020", digits "202121222"⟩,
  ⟨25, 19, digits "021212121021202", digits "01220012"⟩,
  ⟨1, 2, digits "122120021200202", digits "20212122"⟩,
  ⟨7, 5, digits "202021212121021", digits "02021201212"⟩,
  ⟨1, 2, digits "202122120021200", digits "2021222120"⟩,
  ⟨25, 19, digits "020212121210212", digits "012201212"⟩]

private def path01 : Forward.Track := [
  ⟨5, 6, digits "202121212102120", digits "22202121222"⟩,
  ⟨1, 1, digits "212212002120020", digits "02020021220"⟩,
  ⟨7, 6, digits "120202121212102", digits "121212020012"⟩,
  ⟨5, 5, digits "121212102120202", digits "12120021220"⟩,
  ⟨1, 3, digits "212002120020212", digits "0212020212"⟩,
  ⟨7, 7, digits "202121212102120", digits "020122202"⟩,
  ⟨1, 2, digits "212212002120020", digits "202020200"⟩,
  ⟨25, 19, digits "021212121021202", digits "012200212"⟩,
  ⟨1, 2, digits "122120021200202", digits "202120202"⟩,
  ⟨7, 5, digits "202021212121021", digits "02021212202"⟩,
  ⟨1, 2, digits "202122120021200", digits "20212212122"⟩,
  ⟨25, 19, digits "020212121210212", digits "012201212"⟩]

private def path11 : Forward.Track := [
  ⟨5, 6, digits "202121212102120", digits "22202122012"⟩,
  ⟨1, 1, digits "212212002120020", digits "020200202012"⟩,
  ⟨7, 6, digits "120202121212102", digits "121212020201"⟩,
  ⟨5, 5, digits "121212102120202", digits "121200202021"⟩,
  ⟨1, 3, digits "212002120020212", digits "021202001220"⟩,
  ⟨7, 7, digits "202121212102120", digits "0201222222"⟩,
  ⟨1, 2, digits "212212002120020", digits "202020202"⟩,
  ⟨25, 19, digits "021212121021202", digits "012201212"⟩,
  ⟨1, 2, digits "122120021200202", digits "20212002"⟩,
  ⟨7, 5, digits "202021212121021", digits "02021200212"⟩,
  ⟨1, 2, digits "202122120021200", digits "20212222012"⟩,
  ⟨25, 19, digits "020212121210212", digits "012200212"⟩]

private def route : Bool → Bool → Forward.Track
  | false, false => stem0 ++ path00
  | true, false => stem1 ++ path10
  | false, true => stem0 ++ path01
  | true, true => stem1 ++ path11


private theorem checked (a c : Bool) :
    Forward.inspect pulse (lead (!(a && c))) (route a c) (bits c) 0 pulse (lead a)=true := by
  cases a <;> cases c <;> decide +kernel

theorem transport {x : Tape} {n i : Nat} {a c : Bool} (hn : 2≤n)
    (h : Primed x n pulse (15*i) (lead a)) (w : Window x n 266 (bits c).testBit) :
    Primed x (n+266) pulse (15*(i+12)) (lead (!(a && c))) := by
  exact advance hn (checked a c) (by cases a <;> cases c <;> rfl)
    (by cases a <;> cases c <;> rfl) h w

theorem steadyBits (c : Bool) : Steady pulse pulse (bits c) 266 := by
  cases c <;> apply steady <;> decide +kernel

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated
