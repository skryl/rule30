import Rule30.BobbinRelayRailTwentyThreeParallelFieldWriteQuadSwitchHead

/-!
Six finite transfers across the 77 rays starting at the Toffoli bit, with both possible values at the contact for all eight input rows.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad.Pulse.Switch
open Field.Link

def mark (z : Bool) := digits (if z then "22201220" else "22202")

def t1 : Bool → Bool → Bool → Bool → Trace
  | false, false, false, false => digits "012202122212121"
  | false, false, false, true => digits "01220212221200"
  | false, false, true, false => digits "212020202020201"
  | false, false, true, true => digits "2120202020202122"
  | false, true, false, false => digits "2201212020012201"
  | _, true, false, true => digits "22012120200121"
  | false, true, true, false => digits "20002021221"
  | false, true, true, true => digits "200020202121"
  | true, false, false, false => digits "0122021221212121"
  | true, false, false, true => digits "0122021222021"
  | true, false, true, false => digits "212020202020202"
  | true, false, true, true => digits "212020202021"
  | true, true, false, false => digits "22012120202021"
  | true, true, true, false => digits "2000202122212122"
  | true, true, true, true => digits "200020202120"

def t2 : Bool → Bool → Bool → Bool → Trace
  | false, false, false, false => digits "201222121220000012201220"
  | false, false, false, true => digits "20122212122000001220121"
  | false, false, true, false => digits "121212121202000021222221"
  | false, false, true, true => digits "1212121212020000212222021"
  | false, true, false, false => digits "22120122020122000012200"
  | _, true, false, true => digits "22120122020122000012201"
  | false, true, true, false => digits "21212221212212002021221"
  | _, true, true, true => digits "21212221212212012120202"
  | true, false, false, false => digits "2012221212200000121212200"
  | true, false, false, true => digits "201222121220000012200121"
  | true, false, true, false => digits "12121212120200002122221"
  | true, false, true, true => digits "12121212120200002122202"
  | true, true, false, false => digits "221201220201220000002122"
  | true, true, true, false => digits "212122212122120020212121"

def t3 : Bool → Bool → Bool → Bool → Trace
  | false, false, false, false => digits "22012201220121220121212012121221"
  | false, false, false, true => digits "2201220122012122012121201212122202"
  | false, false, true, false => digits "22012201220212020212012121202002"
  | false, false, true, true => digits "2201220122021202021201212120200020"
  | false, true, false, false => digits "22012201220122000202012221212220"
  | _, true, false, true => digits "2201220122012200020201222121222121"
  | false, true, true, false => digits "2201220122020020202012202121222"
  | _, true, true, true => digits "220122012202002020201220202121222"
  | true, false, false, false => digits "220122012201212201212120121212121"
  | true, false, false, true => digits "2201220122012122012121201212120121"
  | true, false, true, false => digits "22012201220212020212012121202001"
  | true, false, true, true => digits "2201220122021202021201212120202121"
  | true, true, false, false => digits "22012201220122000202012221212200"
  | true, true, true, false => digits "220122012202002020201220212122121"

def t4 : Bool → Bool → Bool → Bool → Trace
  | _, false, false, false => digits "012220122012121212202021201212121220202121"
  | _, false, false, true => digits "01222012201212121220202120121212122020212002"
  | _, false, true, false => digits "01222012201212121220202120121212121212120"
  | false, false, true, true => digits "012220122012121212202021201212121212121212202"
  | _, true, false, false => digits "01222012201212121220202120121212121212120"
  | _, true, false, true => digits "01222012201212121220202120121212121212121221"
  | _, true, true, false => digits "01222012201212121220202120121212121212002"
  | _, true, true, true => digits "0122201220121212122020212012121212122220122"
  | true, false, true, true => digits "0122201220121212122020212012121212121212200"

def t5 : Bool → Bool → Bool → Bool → Trace
  | _, false, false, false => digits "212020201221212202121222212001212220212121212121200"
  | _, false, false, true => digits "21202020122121220212122221200121222021212121212120200"
  | _, false, true, false => digits "21202020122121220212122221200121222021212121212221"
  | false, false, true, true => digits "212020201221212202121222212001212220212121212122201221"
  | _, true, false, false => digits "21202020122121220212122221200121222021212121212221"
  | _, true, false, true => digits "212020201221212202121222212001212220212121212122201220"
  | _, true, true, false => digits "21202020122121220212122221200121222021212121212200"
  | _, true, true, true => digits "2120202012212122021212222120012122202121212121222021"
  | true, false, true, true => digits "2120202012212122021212222120012122202121212121222021"

theorem check1 (h b c z : Bool) :
    examine 12 (code b c z) [] (inputTrace h b) (t1 h b c z)=true := by
  cases h <;> cases b <;> cases c <;> cases z <;> decide +kernel

theorem check2 (h b c z : Bool) :
    examine 12 ((code b c z) >>> 14) [] (t1 h b c z) (t2 h b c z)=true := by
  cases h <;> cases b <;> cases c <;> cases z <;> decide +kernel

theorem check3 (h b c z : Bool) :
    examine 12 ((code b c z) >>> 28) [] (t2 h b c z) (t3 h b c z)=true := by
  cases h <;> cases b <;> cases c <;> cases z <;> decide +kernel

theorem check4 (h b c z : Bool) :
    examine 12 0x4e3 [] (t3 h b c z) (t4 h b c z)=true := by
  cases h <;> cases b <;> cases c <;> cases z <;> decide +kernel

theorem check5 (h b c z : Bool) :
    examine 12 0x2f23 [] (t4 h b c z) (t5 h b c z)=true := by
  cases h <;> cases b <;> cases c <;> cases z <;> decide +kernel

theorem check6 (h b c z : Bool) :
    examine 5 0x39 [] (t5 h b c z) (prior.reverse ++ mark z)=true := by
  cases h <;> cases b <;> cases c <;> cases z <;> decide +kernel

end Quad.Pulse.Switch

end Rule30.Grid.Revisit.Visit
