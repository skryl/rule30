import Rule30.BobbinRelayRailTwinStageTurnGatedRear

/-!
The four forward cases through the generated choice. The incoming
marker is overwritten, the complete pulse count survives.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Rear
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 230000000

def finalBlock : Bool → Nat
  | false => 0xc2c35da135b4b00ef13d5d9e501eaecf24d845c7830a2f2234db47bb3c80f5b882c02930e844824c409a9944cf9407
  | true => 0xc2c35da135b4b00ef13d5d9e501eaecf24d845c7830a2f2234db47bb3c80f5b882c02930e844824c409a9944cf949e

def card : Bool → Nat
  | false => 0xc2c35da135b4b00ef13d5d9e501eaecf24d845c7830a2f2234db47bb3c80f5b882c02930e844824c409a9944cf9407ae1f280f503117
  | true => 0xc2c35da135b4b00ef13d5d9e501eaecf24d845c7830a2f2234db47bb3c80f5b882c02930e844824c409a9944cf949eae1f280f503117

private def course00 : Forward.Track := [
  ⟨1, 2, digits "021221200212002", digits "1222021212"⟩,
  ⟨25, 20, digits "202121212102120", digits "122120202"⟩,
  ⟨5, 6, digits "212102120202121", digits "22020202"⟩,
  ⟨5, 6, digits "120202121212102", digits "2121212"⟩,
  ⟨1, 1, digits "020212212002120", digits "02020202"⟩,
  ⟨7, 6, digits "102120202121212", digits "121212020"⟩,
  ⟨1, 1, digits "120020212212002", digits "12212001212"⟩,
  ⟨7, 8, digits "212102120202121", digits "020001212"⟩,
  ⟨5, 8, digits "120202121212102", digits "120202"⟩,
  ⟨1, 3, digits "020212212002120", digits "01212"⟩,
  ⟨25, 19, digits "202021212121021", digits "12202"⟩,
  ⟨1, 3, digits "202122120021200", digits "20212"⟩,
  ⟨7, 6, digits "021202021212121", digits "02120"⟩,
  ⟨1, 2, digits "200202122120021", digits "21222"⟩,
  ⟨25, 17, digits "212020212121210", digits "1220202"⟩,
  ⟨1, 3, digits "002021221200212", digits "2021212"⟩,
  ⟨7, 6, digits "210212020212121", digits "0212002"⟩,
  ⟨1, 2, digits "212002021221200", digits "2122220"⟩,
  ⟨25, 17, digits "102120202121212", digits "122020212"⟩,
  ⟨1, 3, digits "120020212212002", digits "202121212"⟩,
  ⟨7, 6, digits "212102120202121", digits "0212002122"⟩,
  ⟨1, 2, digits "002120020212212", digits "2122220122"⟩,
  ⟨7, 5, digits "121212102120202", digits "020021221212"⟩,
  ⟨1, 2, digits "212002120020212", digits "202002020202"⟩,
  ⟨25, 19, digits "212121021202021", digits "0122002120202"⟩,
  ⟨1, 2, digits "120021200202122", digits "2021202020012"⟩,
  ⟨25, 17, digits "121210212020212", digits "12121200121220"⟩,
  ⟨1, 3, digits "200212002021221", digits "2120000212202"⟩,
  ⟨7, 6, digits "212121210212020", digits "0121202001212"⟩,
  ⟨1, 2, digits "221200212002021", digits "2020200002122"⟩,
  ⟨25, 17, digits "121212102120202", digits "12122202121221"⟩,
  ⟨1, 3, digits "212002120020212", digits "21212020202122"⟩,
  ⟨7, 6, digits "202121212102120", digits "012120200002"⟩,
  ⟨5, 3, digits "212102120202121", digits "12002122020202"⟩,
  ⟨5, 6, digits "120202121212102", digits "20212202121212"⟩,
  ⟨5, 4, digits "121212102120202", digits "02001212121220"⟩,
  ⟨1, 2, digits "212002120020212", digits "2020122012200"⟩,
  ⟨7, 8, digits "202121212102120", digits "000202020212"⟩,
  ⟨1, 3, digits "212212002120020", digits "12122202122"⟩,
  ⟨25, 20, digits "021212121021202", digits "012201212012"⟩,
  ⟨1, 2, digits "122120021200202", digits "20212002120"⟩,
  ⟨7, 5, digits "202021212121021", digits "02021200212212"⟩,
  ⟨1, 2, digits "202122120021200", digits "20212222012212"⟩,
  ⟨25, 19, digits "020212121210212", digits "012200212"⟩]

private theorem check00 : Forward.inspect pulse (lead false) course00
    (card false) 27 pulse (mid false)=true := by decide +kernel

private def course01 : Forward.Track := [
  ⟨1, 2, digits "021221200212002", digits "1222021212"⟩,
  ⟨25, 20, digits "202121212102120", digits "122120202"⟩,
  ⟨5, 6, digits "212102120202121", digits "22020202"⟩,
  ⟨5, 6, digits "120202121212102", digits "2121212"⟩,
  ⟨1, 1, digits "020212212002120", digits "02020202"⟩,
  ⟨7, 6, digits "102120202121212", digits "121212020"⟩,
  ⟨5, 5, digits "202121212102120", digits "1212002"⟩,
  ⟨1, 3, digits "212212002120020", digits "0212020"⟩,
  ⟨7, 7, digits "120202121212102", digits "0201222"⟩,
  ⟨1, 2, digits "020212212002120", digits "2020202"⟩,
  ⟨25, 19, digits "202021212121021", digits "01220"⟩,
  ⟨1, 2, digits "202122120021200", digits "20212"⟩,
  ⟨7, 5, digits "021202021212121", digits "020212"⟩,
  ⟨1, 2, digits "200202122120021", digits "202122"⟩,
  ⟨25, 19, digits "212020212121210", digits "01220"⟩,
  ⟨1, 2, digits "002021221200212", digits "20212"⟩,
  ⟨7, 5, digits "210212020212121", digits "020212"⟩,
  ⟨1, 2, digits "212002021221200", digits "202122"⟩,
  ⟨25, 19, digits "102120202121212", digits "01220"⟩,
  ⟨1, 2, digits "120020212212002", digits "20212"⟩,
  ⟨7, 5, digits "212102120202121", digits "020212"⟩,
  ⟨1, 2, digits "002120020212212", digits "202122"⟩,
  ⟨7, 8, digits "121212102120202", digits "002"⟩,
  ⟨1, 3, digits "212002120020212", digits "020"⟩,
  ⟨25, 20, digits "212121021202021", digits "002"⟩,
  ⟨1, 2, digits "120021200202122", digits "200"⟩,
  ⟨25, 17, digits "121210212020212", digits "12202"⟩,
  ⟨1, 3, digits "200212002021221", digits "20212"⟩,
  ⟨7, 6, digits "212121210212020", digits "02120"⟩,
  ⟨1, 2, digits "221200212002021", digits "21222"⟩,
  ⟨25, 17, digits "121212102120202", digits "1220202"⟩,
  ⟨1, 3, digits "212002120020212", digits "2021212"⟩,
  ⟨7, 6, digits "202121212102120", digits "0212002"⟩,
  ⟨5, 3, digits "212102120202121", digits "121212120"⟩,
  ⟨5, 6, digits "120202121212102", digits "2020212"⟩,
  ⟨5, 4, digits "121212102120202", digits "02002122"⟩,
  ⟨1, 2, digits "212002120020212", digits "20200202"⟩,
  ⟨7, 8, digits "202121212102120", digits "00212212"⟩,
  ⟨1, 3, digits "212212002120020", digits "0202122"⟩,
  ⟨25, 20, digits "021212121021202", digits "0020200"⟩,
  ⟨1, 2, digits "122120021200202", digits "2001212"⟩,
  ⟨7, 5, digits "202021212121021", digits "020201220"⟩,
  ⟨1, 2, digits "202122120021200", digits "2021201212"⟩,
  ⟨25, 19, digits "020212121210212", digits "012201212"⟩]

private theorem check01 : Forward.inspect pulse (lead true) course01
    (card true) 27 pulse (mid false)=true := by decide +kernel

private def course10 : Forward.Track := [
  ⟨1, 2, digits "021221200212002", digits "122201212"⟩,
  ⟨25, 20, digits "202121212102120", digits "1220202"⟩,
  ⟨5, 6, digits "212102120202121", digits "212122"⟩,
  ⟨5, 4, digits "120202121212102", digits "0200202"⟩,
  ⟨1, 2, digits "020212212002120", digits "1212220"⟩,
  ⟨7, 6, digits "102120202121212", digits "121220"⟩,
  ⟨1, 3, digits "120020212212002", digits "02020"⟩,
  ⟨7, 7, digits "212102120202121", digits "02020"⟩,
  ⟨5, 8, digits "120202121212102", digits "1212"⟩,
  ⟨1, 3, digits "020212212002120", digits "02"⟩,
  ⟨25, 19, digits "202021212121021", digits "22"⟩,
  ⟨1, 1, digits "202122120021200", digits "02"⟩,
  ⟨7, 6, digits "021202021212121", digits "1212"⟩,
  ⟨1, 1, digits "200202122120021", digits "12212"⟩,
  ⟨25, 20, digits "212020212121210", digits "12220"⟩,
  ⟨1, 3, digits "002021221200212", digits "200"⟩,
  ⟨7, 6, digits "210212020212121", digits "012"⟩,
  ⟨1, 2, digits "212002021221200", digits "202"⟩,
  ⟨25, 17, digits "102120202121212", digits "1212"⟩,
  ⟨1, 3, digits "120020212212002", digits "212"⟩,
  ⟨7, 6, digits "212102120202121", digits "01212"⟩,
  ⟨1, 2, digits "002120020212212", digits "20202"⟩,
  ⟨7, 5, digits "121212102120202", digits "0202122"⟩,
  ⟨1, 2, digits "212002120020212", digits "2021220"⟩,
  ⟨25, 19, digits "212121021202021", digits "01220002"⟩,
  ⟨1, 2, digits "120021200202122", digits "202121212"⟩,
  ⟨25, 17, digits "121210212020212", digits "12121200012"⟩,
  ⟨1, 3, digits "200212002021221", digits "212000002"⟩,
  ⟨7, 6, digits "212121210212020", digits "0121202020"⟩,
  ⟨1, 2, digits "221200212002021", digits "20202001212"⟩,
  ⟨25, 17, digits "121212102120202", digits "1212220212202"⟩,
  ⟨1, 3, digits "212002120020212", digits "2121202021212"⟩,
  ⟨7, 6, digits "202121212102120", digits "0121202001220"⟩,
  ⟨5, 3, digits "212102120202121", digits "12002122020021"⟩,
  ⟨5, 6, digits "120202121212102", digits "20212202120121"⟩,
  ⟨5, 4, digits "121212102120202", digits "02001212121212"⟩,
  ⟨1, 2, digits "212002120020212", digits "20201220122012"⟩,
  ⟨7, 8, digits "202121212102120", digits "0002020201220"⟩,
  ⟨1, 3, digits "212212002120020", digits "121222020212"⟩,
  ⟨25, 20, digits "021212121021202", digits "01220121212"⟩,
  ⟨1, 2, digits "122120021200202", digits "20212002122"⟩,
  ⟨7, 5, digits "202021212121021", digits "020212002122"⟩,
  ⟨1, 2, digits "202122120021200", digits "202122220122"⟩,
  ⟨25, 19, digits "020212121210212", digits "012200212"⟩]

private theorem check10 : Forward.inspect pulse (lead false) course10
    (card false) 27 pulse (mid true)=true := by decide +kernel

private def course11 : Forward.Track := [
  ⟨1, 2, digits "021221200212002", digits "122201212"⟩,
  ⟨25, 20, digits "202121212102120", digits "1220202"⟩,
  ⟨5, 6, digits "212102120202121", digits "212122"⟩,
  ⟨5, 4, digits "120202121212102", digits "0200202"⟩,
  ⟨1, 2, digits "020212212002120", digits "1212220"⟩,
  ⟨7, 6, digits "102120202121212", digits "121220"⟩,
  ⟨5, 6, digits "202121212102120", digits "20212"⟩,
  ⟨1, 2, digits "212212002120020", digits "12212"⟩,
  ⟨7, 8, digits "120202121212102", digits "020"⟩,
  ⟨1, 2, digits "020212212002120", digits "202"⟩,
  ⟨25, 19, digits "202021212121021", digits "01220"⟩,
  ⟨1, 2, digits "202122120021200", digits "20212"⟩,
  ⟨7, 5, digits "021202021212121", digits "020212"⟩,
  ⟨1, 2, digits "200202122120021", digits "202122"⟩,
  ⟨25, 19, digits "212020212121210", digits "01220"⟩,
  ⟨1, 2, digits "002021221200212", digits "20212"⟩,
  ⟨7, 5, digits "210212020212121", digits "020212"⟩,
  ⟨1, 2, digits "212002021221200", digits "202122"⟩,
  ⟨25, 19, digits "102120202121212", digits "01220"⟩,
  ⟨1, 2, digits "120020212212002", digits "20212"⟩,
  ⟨7, 5, digits "212102120202121", digits "020212"⟩,
  ⟨1, 2, digits "002120020212212", digits "202122"⟩,
  ⟨7, 8, digits "121212102120202", digits "002"⟩,
  ⟨1, 3, digits "212002120020212", digits "020"⟩,
  ⟨25, 20, digits "212121021202021", digits "002"⟩,
  ⟨1, 2, digits "120021200202122", digits "200"⟩,
  ⟨25, 17, digits "121210212020212", digits "12202"⟩,
  ⟨1, 3, digits "200212002021221", digits "20212"⟩,
  ⟨7, 6, digits "212121210212020", digits "02120"⟩,
  ⟨1, 2, digits "221200212002021", digits "21222"⟩,
  ⟨25, 17, digits "121212102120202", digits "1220202"⟩,
  ⟨1, 3, digits "212002120020212", digits "2021212"⟩,
  ⟨7, 6, digits "202121212102120", digits "0212002"⟩,
  ⟨5, 3, digits "212102120202121", digits "121212120"⟩,
  ⟨5, 6, digits "120202121212102", digits "2020212"⟩,
  ⟨5, 4, digits "121212102120202", digits "02002122"⟩,
  ⟨1, 2, digits "212002120020212", digits "20200202"⟩,
  ⟨7, 8, digits "202121212102120", digits "00212212"⟩,
  ⟨1, 3, digits "212212002120020", digits "0202122"⟩,
  ⟨25, 20, digits "021212121021202", digits "0020200"⟩,
  ⟨1, 2, digits "122120021200202", digits "2001212"⟩,
  ⟨7, 5, digits "202021212121021", digits "020201220"⟩,
  ⟨1, 2, digits "202122120021200", digits "2021201212"⟩,
  ⟨25, 19, digits "020212121210212", digits "012201212"⟩]

private theorem check11 : Forward.inspect pulse (lead true) course11
    (card true) 27 pulse (mid true)=true := by decide +kernel



theorem active {x : Tape} {n i : Nat} {a c : Bool} (hn : 2≤n)
    (h : Primed x n pulse (15*i+27) (mid a)) (w : Window x n 432 (card c).testBit) :
    Primed x (n+432) pulse (15*(i+22)) (lead c) := by
  rw [show 15*(i+22)=15*i+27+303 by omega]
  cases a <;> cases c
  · exact Primed.advance hn check00 h w
  · exact Primed.advance hn check01 h w
  · exact Primed.advance hn check10 h w
  · exact Primed.advance hn check11 h w

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Rear
