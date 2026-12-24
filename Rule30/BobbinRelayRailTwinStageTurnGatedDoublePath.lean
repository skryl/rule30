import Rule30.BobbinRelayRailTwinStageTurnGatedDoubleForward

/-!
Four forward trajectories produce one fixed displacement. At the
new cut only the rear test determines the front marker.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Double
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 270000000

def card0 : Nat := 0x18586bb426b69601de27abb3c9361171d830b0d7684d7f4b1026a65133e5eedf70ec18525c74224126204d4ca267cbddbee
def card1 : Nat := 0x18586bb426b69601de27abb3c9361171d830b0d7684d7f4b1026a65133e5eedf70efe1525c74224126204d4ca267cbddbee

def card (c : Bool) := if c then card1 else card0

private def route00 : Forward.Track := [
  ⟨1,2,digits "002021221200212",digits "1220122120"⟩,
  ⟨25,20,digits "120202121212102",digits "1221200212"⟩,
  ⟨1,3,digits "020212212002120",digits "201212212"⟩,
  ⟨25,22,digits "202021212121021",digits "202122"⟩,
  ⟨1,2,digits "202122120021200",digits "1221212"⟩,
  ⟨7,8,digits "021202021212121",digits "0202"⟩,
  ⟨1,2,digits "200202122120021",digits "20212"⟩,
  ⟨25,19,digits "212020212121210",digits "01220"⟩,
  ⟨5,3,digits "212121210212020",digits "1201212"⟩,
  ⟨5,6,digits "210212020212121",digits "201212"⟩,
  ⟨1,2,digits "212002021221200",digits "122012"⟩,
  ⟨7,10,digits "121210212020212",digits "20"⟩,
  ⟨5,4,digits "212020212121210",digits "020"⟩,
  ⟨1,2,digits "002021221200212",digits "202"⟩,
  ⟨25,19,digits "120202121212102",digits "01220"⟩,
  ⟨1,2,digits "020212212002120",digits "20212"⟩,
  ⟨25,17,digits "202021212121021",digits "1212120"⟩,
  ⟨1,3,digits "202122120021200",digits "21200"⟩,
  ⟨7,6,digits "021202021212121",digits "01212"⟩,
  ⟨5,3,digits "021212121021202",digits "1200212"⟩,
  ⟨5,6,digits "121021202021212",digits "202122"⟩,
  ⟨5,4,digits "202021212121021",digits "02001212"⟩,
  ⟨1,2,digits "202122120021200",digits "20201220"⟩,
  ⟨25,19,digits "020212121210212",digits "0122001220"⟩,
  ⟨5,3,digits "121210212020212",digits "120121212020"⟩,
  ⟨5,6,digits "212020212121210",digits "2012122202"⟩,
  ⟨5,4,digits "212121210212020",digits "02020212122"⟩,
  ⟨1,2,digits "221200212002021",digits "20212121212"⟩,
  ⟨25,19,digits "121212102120202",digits "01220002122"⟩,
  ⟨1,2,digits "212002120020212",digits "20212121212"⟩,
  ⟨7,5,digits "202121212102120",digits "02021200202"⟩,
  ⟨1,2,digits "212212002120020",digits "202122220212"⟩,
  ⟨25,19,digits "021212121021202",digits "012201212"⟩,
  ⟨1,2,digits "122120021200202",digits "20212002"⟩,
  ⟨7,5,digits "202021212121021",digits "02021200212"⟩,
  ⟨1,2,digits "202122120021200",digits "20212222012"⟩,
  ⟨25,19,digits "020212121210212",digits "012200212"⟩]

private theorem check00 : Forward.inspect pulse (lead false) route00
    (card false) 9 firstClock (mid false)=true := by decide +kernel

private def route01 : Forward.Track := [
  ⟨1,2,digits "002021221200212",digits "1220122120"⟩,
  ⟨25,20,digits "120202121212102",digits "1221200212"⟩,
  ⟨1,3,digits "020212212002120",digits "201212212"⟩,
  ⟨25,22,digits "202021212121021",digits "202122"⟩,
  ⟨1,2,digits "202122120021200",digits "1221212"⟩,
  ⟨7,8,digits "021202021212121",digits "0202"⟩,
  ⟨1,2,digits "200202122120021",digits "20212"⟩,
  ⟨25,19,digits "212020212121210",digits "01220"⟩,
  ⟨5,3,digits "212121210212020",digits "1201212"⟩,
  ⟨5,6,digits "210212020212121",digits "201212"⟩,
  ⟨5,4,digits "020212121210212",digits "020202"⟩,
  ⟨1,2,digits "021221200212002",digits "2021212"⟩,
  ⟨7,8,digits "212020212121210",digits "00202"⟩,
  ⟨1,3,digits "002021221200212",digits "0200"⟩,
  ⟨25,20,digits "120202121212102",digits "002"⟩,
  ⟨1,2,digits "020212212002120",digits "200"⟩,
  ⟨25,17,digits "202021212121021",digits "12202"⟩,
  ⟨1,3,digits "202122120021200",digits "20212"⟩,
  ⟨7,6,digits "021202021212121",digits "02120"⟩,
  ⟨5,3,digits "021212121021202",digits "121212"⟩,
  ⟨5,6,digits "121021202021212",digits "20202"⟩,
  ⟨5,4,digits "202021212121021",digits "0200212"⟩,
  ⟨1,2,digits "202122120021200",digits "202002"⟩,
  ⟨25,19,digits "020212121210212",digits "012200212"⟩,
  ⟨5,3,digits "121210212020212",digits "12012121212"⟩,
  ⟨5,6,digits "212020212121210",digits "20121221212"⟩,
  ⟨5,4,digits "212121210212020",digits "0202021201212"⟩,
  ⟨1,2,digits "221200212002021",digits "2021212122012"⟩,
  ⟨25,19,digits "121212102120202",digits "01220002020"⟩,
  ⟨1,2,digits "212002120020212",digits "20212121222"⟩,
  ⟨7,5,digits "202121212102120",digits "020212002122"⟩,
  ⟨1,2,digits "212212002120020",digits "202122220122"⟩,
  ⟨25,19,digits "021212121021202",digits "012200212212"⟩,
  ⟨1,2,digits "122120021200202",digits "202120202122"⟩,
  ⟨7,5,digits "202021212121021",digits "020212122020"⟩,
  ⟨1,2,digits "202122120021200",digits "202122121222"⟩,
  ⟨25,19,digits "020212121210212",digits "012201212"⟩]

private theorem check01 : Forward.inspect pulse (lead true) route01
    (card true) 9 firstClock (mid false)=true := by decide +kernel

private def route10 : Forward.Track := [
  ⟨1,2,digits "002021221200212",digits "1220122212"⟩,
  ⟨25,20,digits "120202121212102",digits "1221212122"⟩,
  ⟨1,3,digits "020212212002120",digits "201220122"⟩,
  ⟨25,22,digits "202021212121021",digits "202122"⟩,
  ⟨1,2,digits "202122120021200",digits "1221212"⟩,
  ⟨7,8,digits "021202021212121",digits "0202"⟩,
  ⟨1,2,digits "200202122120021",digits "20212"⟩,
  ⟨25,19,digits "212020212121210",digits "01220"⟩,
  ⟨5,3,digits "212121210212020",digits "1201212"⟩,
  ⟨5,6,digits "210212020212121",digits "201212"⟩,
  ⟨1,2,digits "212002021221200",digits "122012"⟩,
  ⟨7,10,digits "121210212020212",digits "20"⟩,
  ⟨5,4,digits "212020212121210",digits "020"⟩,
  ⟨1,2,digits "002021221200212",digits "202"⟩,
  ⟨25,19,digits "120202121212102",digits "01220"⟩,
  ⟨1,2,digits "020212212002120",digits "20212"⟩,
  ⟨25,17,digits "202021212121021",digits "1212120"⟩,
  ⟨1,3,digits "202122120021200",digits "21200"⟩,
  ⟨7,6,digits "021202021212121",digits "01212"⟩,
  ⟨5,3,digits "021212121021202",digits "1200212"⟩,
  ⟨5,6,digits "121021202021212",digits "202122"⟩,
  ⟨5,4,digits "202021212121021",digits "02001212"⟩,
  ⟨1,2,digits "202122120021200",digits "20201220"⟩,
  ⟨25,19,digits "020212121210212",digits "0122001220"⟩,
  ⟨5,3,digits "121210212020212",digits "120121212020"⟩,
  ⟨5,6,digits "212020212121210",digits "2012122202"⟩,
  ⟨5,4,digits "212121210212020",digits "02020212122"⟩,
  ⟨1,2,digits "221200212002021",digits "20212121212"⟩,
  ⟨25,19,digits "121212102120202",digits "01220002122"⟩,
  ⟨1,2,digits "212002120020212",digits "20212121212"⟩,
  ⟨7,5,digits "202121212102120",digits "02021200202"⟩,
  ⟨1,2,digits "212212002120020",digits "202122220212"⟩,
  ⟨25,19,digits "021212121021202",digits "012201212"⟩,
  ⟨1,2,digits "122120021200202",digits "20212002"⟩,
  ⟨7,5,digits "202021212121021",digits "02021200212"⟩,
  ⟨1,2,digits "202122120021200",digits "20212222012"⟩,
  ⟨25,19,digits "020212121210212",digits "012200212"⟩]

private theorem check10 : Forward.inspect pulse (lead false) route10
    (card false) 9 firstClock (mid true)=true := by decide +kernel

private def route11 : Forward.Track := [
  ⟨1,2,digits "002021221200212",digits "1220122212"⟩,
  ⟨25,20,digits "120202121212102",digits "1221212122"⟩,
  ⟨1,3,digits "020212212002120",digits "201220122"⟩,
  ⟨25,22,digits "202021212121021",digits "202122"⟩,
  ⟨1,2,digits "202122120021200",digits "1221212"⟩,
  ⟨7,8,digits "021202021212121",digits "0202"⟩,
  ⟨1,2,digits "200202122120021",digits "20212"⟩,
  ⟨25,19,digits "212020212121210",digits "01220"⟩,
  ⟨5,3,digits "212121210212020",digits "1201212"⟩,
  ⟨5,6,digits "210212020212121",digits "201212"⟩,
  ⟨5,4,digits "020212121210212",digits "020202"⟩,
  ⟨1,2,digits "021221200212002",digits "2021212"⟩,
  ⟨7,8,digits "212020212121210",digits "00202"⟩,
  ⟨1,3,digits "002021221200212",digits "0200"⟩,
  ⟨25,20,digits "120202121212102",digits "002"⟩,
  ⟨1,2,digits "020212212002120",digits "200"⟩,
  ⟨25,17,digits "202021212121021",digits "12202"⟩,
  ⟨1,3,digits "202122120021200",digits "20212"⟩,
  ⟨7,6,digits "021202021212121",digits "02120"⟩,
  ⟨5,3,digits "021212121021202",digits "121212"⟩,
  ⟨5,6,digits "121021202021212",digits "20202"⟩,
  ⟨5,4,digits "202021212121021",digits "0200212"⟩,
  ⟨1,2,digits "202122120021200",digits "202002"⟩,
  ⟨25,19,digits "020212121210212",digits "012200212"⟩,
  ⟨5,3,digits "121210212020212",digits "12012121212"⟩,
  ⟨5,6,digits "212020212121210",digits "20121221212"⟩,
  ⟨5,4,digits "212121210212020",digits "0202021201212"⟩,
  ⟨1,2,digits "221200212002021",digits "2021212122012"⟩,
  ⟨25,19,digits "121212102120202",digits "01220002020"⟩,
  ⟨1,2,digits "212002120020212",digits "20212121222"⟩,
  ⟨7,5,digits "202121212102120",digits "020212002122"⟩,
  ⟨1,2,digits "212212002120020",digits "202122220122"⟩,
  ⟨25,19,digits "021212121021202",digits "012200212212"⟩,
  ⟨1,2,digits "122120021200202",digits "202120202122"⟩,
  ⟨7,5,digits "202021212121021",digits "020212122020"⟩,
  ⟨1,2,digits "202122120021200",digits "202122121222"⟩,
  ⟨25,19,digits "020212121210212",digits "012201212"⟩]

private theorem check11 : Forward.inspect pulse (lead true) route11
    (card true) 9 firstClock (mid true)=true := by decide +kernel

theorem combine {x : Tape} {n : Nat} {c : Bool}
    (w : Window x n 130 stem.testBit) (u : Window x (n+130) 277 (suffix c).testBit) :
    Window x (n+14) 393 (card c).testBit := by
  intro k hk
  by_cases t : k<116
  · have r : (card c)%2^116=stem >>> 14 := by cases c <;> decide +kernel
    have e := congrArg (fun v : Nat => v.testBit k) r.symm
    rw [Nat.add_assoc,w _ (by omega)]
    simpa only [Nat.testBit_shiftRight,Nat.testBit_mod_two_pow,decide_eq_true t,
      Bool.true_and] using e
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 116≤k by omega)
  have r : suffix c=card c >>> 116 := by cases c <;> decide +kernel
  rw [←Nat.add_assoc,u _ (by omega),r,Nat.testBit_shiftRight]

theorem active {x : Tape} {n i : Nat} {a c : Bool} (hn : 2≤n)
    (h : LongFront x (n+14) firstClock (15*i+9) (mid a))
    (w : Window x (n+14) 393 (card c).testBit) :
    LongFront x (n+407) pulse (15*(i+19)) (lead c) := by
  rw [show 15*(i+19)=15*i+9+276 by omega]
  cases a <;> cases c
  · exact LongFront.advance (n:=n+14) (k:=i) (by omega) check00 h w
  · exact LongFront.advance (n:=n+14) (k:=i) (by omega) check01 h w
  · exact LongFront.advance (n:=n+14) (k:=i) (by omega) check10 h w
  exact LongFront.advance (n:=n+14) (k:=i) (by omega) check11 h w

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Double
