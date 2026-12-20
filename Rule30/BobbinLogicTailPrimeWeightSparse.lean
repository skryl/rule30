import Rule30.BobbinLogicTailPrimeWeightRange
import Rule30.ComplexityDriftMachine

/-! Nineteen physical count positions for a uniform ten-state scan. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan

namespace Field.Pair.Prime
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 2048

namespace Weight.Range.Sparse

/-- The first physical slot has zero count. Other slots have gaps one or two. -/
def pos (i : Nat) : Nat := [0,1,3,4,6,7,9,11,12,13,14,15,16,17,18,19,21,23,25][i]?.getD 0

def device : Device where
  front := [0,0,0,0,0,0,0,0,0,0,0,2,1,2]
  input := digits "20012201220122002121201212200012202"
  before := 13
  width := 406
  raw := 0x36845a5d8c5349bb3c4c33448e889caa0100398bb8b76a59e9f7772414df0a6d68f1870a496e01658082a457da3ca753882e44
  prelude := digits "202001212201220122012121212121202001212020012120202120020202020202021220212122202122012202001212121212200212020202020201222121220021221212121212121202020202002020012120200122012212012120012122000202012221200212201220200212201220200212201220200212201220200212201220200212201220"
  back := [1,1,1,0,0,0,3,0,0,0,0]
  after := 12

def sensor : Rule30.Complexity.Sweep.Drift.Sensor :=
  ⟨device.duration,device.size,device.load⟩

theorem time : sensor.ticks=576 := rfl
theorem width : sensor.width=854 := rfl

private def enter : List Hop := [
    ⟨1,[],digits "20212121"⟩,
    ⟨1,[],digits "12202122"⟩,
    ⟨0,[],digits "200212200020202021"⟩,
    ⟨1,[],digits "2002020122212122000"⟩,
    ⟨1,[],digits "202121212201220"⟩,
    ⟨1,[],digits "1220212212002"⟩,
    ⟨0,[],digits "2002122000202020212200"⟩,
    ⟨1,[],digits "200202012221212200020"⟩,
    ⟨1,[],digits "2021212122012200002"⟩,
    ⟨1,[],digits "1220212212002120202"⟩,
    ⟨0,[],digits "20021220002020202122001212201"⟩,
    ⟨2,[(14,digits "22120121220122120020202020202012220212121")],digits "2002020012120001220122021212220"⟩,
    ⟨1,[],digits "20020200122020202001212020020202"⟩,
    ⟨2,[(14,digits "221201212201220212122120021212121212122021221")],digits "20012201220122002121201212200012202"⟩]

private theorem begin_ok : device.entrance enter=true := by decide +kernel

/- Store only the extra trits forced after the known input. Compute each
   deterministic prefix from the incoming trits. The ordinary checker
   verifies the entire expanded trace including every extra trit. -/
private def produced (l : Nat) : Nat → Trace → Trace → Trace
  | _,[],v => v
  | w,q::t,v => readEnd l w :: produced l (Repeat.nextBits q w) t v

private def unfoldCuts : Nat → Trace → List Cut → List Cut
  | _,_,[] => []
  | w,u,(l,t)::cs =>
      let v := produced l w u t
      (l,v) :: unfoldCuts (w/2^(l+2)) v cs

private def track (i : Nat) (v : Trace) (c : List Cut) (p : List Hop) : Route :=
  ⟨v,unfoldCuts device.raw ((stack i).reverse++device.input) c,p⟩

private def route (i : Fin 19) : Route := match i.val with
  | 0 => track 0 (digits "20021220122020021220122020021220122020020")
      [(18,digits "122012201220200"),
      (18,digits "012121212222120"),
      (18,digits "120121200202121"),
      (18,digits "2122121212222"),
      (18,digits "20212012121212"),
      (18,digits "212002122120122"),
      (18,digits "12122012221212"),
      (18,digits "12122120021212"),
      (18,digits "12020212222012"),
      (18,digits "12120001220212"),
      (18,digits "212122000212220"),
      (18,digits "122220122002122"),
      (18,digits "20012120201222"),
      (18,digits "012121212220"),
      (18,digits "212122202122120"),
      (18,digits "212221212220"),
      (18,digits "2012212002020"),
      (18,digits "012212002020202"),
      (18,digits "1212222012212")]
    [
    ⟨4,[],digits "20020"⟩,
    ⟨1,[],digits "20020"⟩,
    ⟨1,[],digits "20020200"⟩,
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨0,[],digits "200212200020"⟩,
    ⟨3,[(14,digits "22120121220122120020202"), (14,digits "1212120202001212120202001212012201")],digits "2001220202"⟩,
    ⟨1,[],digits "20020202"⟩,
    ⟨1,[],digits "202122"⟩,
    ⟨1,[],digits "1222"⟩,
    ⟨0,[],digits "200212200020"⟩]
  | 1 => track 1 (digits "20021220122020021220122020021220002")
      [(14,digits "2122120202"),
      (14,digits "22001212000"),
      (14,digits "12002122202"),
      (14,digits "212201220122"),
      (14,digits "020202002122"),
      (14,digits "2202020212"),
      (14,digits "221212002020"),
      (14,digits "212122202121"),
      (14,digits "202020202122"),
      (14,digits "202121212012"),
      (14,digits "002021212"),
      (14,digits "202020202"),
      (14,digits "1212012200"),
      (14,digits "220012201220"),
      (14,digits "212001212201"),
      (14,digits "00121212122"),
      (14,digits "202120121200"),
      (14,digits "12202002020"),
      (14,digits "12020021220"),
      (14,digits "020212222012"),
      (14,digits "221200202121"),
      (14,digits "202122012122"),
      (14,digits "202121212121"),
      (14,digits "012120121212")]
    [
    ⟨3,[],digits "20021220002"⟩,
    ⟨1,[],digits "20021220002"⟩,
    ⟨1,[],digits "20021220002"⟩,
    ⟨1,[],digits "20020201"⟩,
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨2,[(14,digits "2212012121"), (14,digits "121212020200121212122")],digits "20020200"⟩,
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨0,[],digits "200212200020"⟩,
    ⟨1,[],digits "20020201222"⟩]
  | 2 => track 3 (digits "20021220122020021220002")
      [(16,digits "120021221212"),
      (16,digits "212020212212"),
      (16,digits "021212121212"),
      (16,digits "121202000122"),
      (16,digits "212002122020"),
      (16,digits "212121222201"),
      (16,digits "222201221212"),
      (16,digits "012122202012"),
      (16,digits "202020202122"),
      (16,digits "212202002020"),
      (16,digits "121212000122"),
      (16,digits "1222121212"),
      (16,digits "220121212000"),
      (16,digits "201220121212"),
      (16,digits "2012212002"),
      (16,digits "012202002020"),
      (16,digits "202122212122"),
      (16,digits "212120202021"),
      (16,digits "121222021221"),
      (16,digits "122012202120"),
      (16,digits "212000121200"),
      (16,digits "20212222012")]
    [
    ⟨2,[],digits "20021220002"⟩,
    ⟨1,[],digits "20021220002"⟩,
    ⟨1,[],digits "20021220002"⟩,
    ⟨1,[],digits "20020201"⟩,
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨2,[(14,digits "2212012121"), (14,digits "121212020200121212122")],digits "20020200"⟩,
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨0,[],digits "200212200020"⟩,
    ⟨1,[],digits "20020201222"⟩]
  | 3 => track 4 (digits "200212201220200212201220202020202")
      [(18,digits "1222222221200"),
      (18,digits "01222012200212"),
      (18,digits "2012212012202"),
      (18,digits "02122121222021"),
      (18,digits "12120021221201"),
      (18,digits "21200202121220"),
      (18,digits "00121201220202"),
      (18,digits "01220122120012"),
      (18,digits "202000021222"),
      (18,digits "12122120122012"),
      (18,digits "20200121212122"),
      (18,digits "1220021220002"),
      (18,digits "12212121221212"),
      (18,digits "02121212120122"),
      (18,digits "2121200212012"),
      (18,digits "21201220122212"),
      (18,digits "21200021221201"),
      (18,digits "22021201212012"),
      (18,digits "21212121220002")]
    [
    ⟨3,[],digits "2002121221"⟩,
    ⟨1,[],digits "2002122001"⟩,
    ⟨1,[],digits "2002122001"⟩,
    ⟨1,[],digits "20020200"⟩,
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨2,[(14,digits "2212012121"), (14,digits "121212020200121212122")],digits "20020200"⟩,
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨0,[],digits "200212200020"⟩,
    ⟨1,[],digits "20020201222"⟩]
  | 4 => track 6 (digits "200212201220202020202")
      [(16,digits "202121212120"),
      (16,digits "222021220121"),
      (16,digits "20200212212"),
      (16,digits "122012201221"),
      (16,digits "202012212002"),
      (16,digits "201220202122"),
      (16,digits "20122012120"),
      (16,digits "002122120012"),
      (16,digits "212002021201"),
      (16,digits "02001212200"),
      (16,digits "20212201212"),
      (16,digits "212212121201"),
      (16,digits "212121212002"),
      (16,digits "212202122120"),
      (16,digits "201212121222"),
      (16,digits "2000212222"),
      (16,digits "220121212121"),
      (16,digits "121212121212"),
      (16,digits "22212121200"),
      (16,digits "202120122020"),
      (16,digits "021212122202"),
      (16,digits "1200212200")]
    [
    ⟨2,[],digits "2002121221"⟩,
    ⟨1,[],digits "2002122001"⟩,
    ⟨1,[],digits "2002122001"⟩,
    ⟨1,[],digits "20020200"⟩,
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨2,[(14,digits "2212012121"), (14,digits "121212020200121212122")],digits "20020200"⟩,
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨0,[],digits "200212200020"⟩,
    ⟨1,[],digits "20020201222"⟩]
  | 5 => track 7 (digits "200212201220200212201220202020202")
      [(18,digits "21221200012201"),
      (18,digits "22021201212020"),
      (18,digits "21200202020202"),
      (18,digits "1212122121212"),
      (18,digits "2020212220202"),
      (18,digits "1220200202020"),
      (18,digits "12200121212020"),
      (18,digits "2122020202122"),
      (18,digits "20122202121220"),
      (18,digits "22121222012201"),
      (18,digits "20012201222012"),
      (18,digits "22220121202020"),
      (18,digits "00021221200012"),
      (18,digits "21212122201220"),
      (18,digits "12120121200"),
      (18,digits "02120121212120"),
      (18,digits "12120002122202"),
      (18,digits "22202120122020"),
      (18,digits "2212121212120")]
    [
    ⟨3,[],digits "2002121221"⟩,
    ⟨1,[],digits "2002122001"⟩,
    ⟨1,[],digits "2002122001"⟩,
    ⟨1,[],digits "20020200"⟩,
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨2,[(14,digits "2212012121"), (14,digits "121212020200121212122")],digits "20020200"⟩,
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨0,[],digits "200212200020"⟩,
    ⟨1,[],digits "20020201222"⟩]
  | 6 => track 9 (digits "2021212121212121")
      [(18,digits "1212002020200"),
      (18,digits "2012212120200"),
      (18,digits "2212002122212"),
      (18,digits "2202021201220"),
      (18,digits "0202012202021"),
      (18,digits "1212120021221"),
      (18,digits "2122212122220"),
      (18,digits "2220212121200"),
      (18,digits "0202121222020"),
      (18,digits "0202020202000"),
      (18,digits "2021212220122"),
      (18,digits "1212122120021"),
      (18,digits "2000122012221"),
      (18,digits "1222012201212"),
      (18,digits "2220212012120"),
      (18,digits "1220202021212"),
      (18,digits "2212121220122"),
      (18,digits "2120122121212"),
      (18,digits "1221200212212")]
    [
    ⟨1,[],digits "200212221201220202"⟩,
    ⟨2,[],digits "2120121"⟩,
    ⟨1,[],digits "2001220202"⟩,
    ⟨1,[],digits "20020202"⟩,
    ⟨1,[],digits "202122"⟩,
    ⟨1,[],digits "1222"⟩,
    ⟨2,[(14,digits "2212012121"), (14,digits "121212020200121212122")],digits "20020200"⟩,
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨0,[],digits "200212200020"⟩,
    ⟨1,[],digits "20020201222"⟩]
  | 7 => track 11 (digits "2021212121212121")
      [(18,digits "0202020202121"),
      (18,digits "2212012220212"),
      (18,digits "12121212000"),
      (18,digits "2121220202120"),
      (18,digits "202020212122"),
      (18,digits "2122121202020"),
      (18,digits "1202020212012"),
      (18,digits "1202001212020"),
      (18,digits "2120122012120"),
      (18,digits "1200202012220"),
      (18,digits "1221212200121"),
      (18,digits "2121212120000"),
      (18,digits "1212000122012"),
      (18,digits "212122201220"),
      (18,digits "2121222021201"),
      (18,digits "1220122020202"),
      (18,digits "002122121212"),
      (18,digits "0202021201221"),
      (18,digits "1200212212002")]
    [
    ⟨1,[],digits "200212221201220202"⟩,
    ⟨2,[],digits "2120121"⟩,
    ⟨1,[],digits "2001220202"⟩,
    ⟨1,[],digits "20020202"⟩,
    ⟨1,[],digits "202122"⟩,
    ⟨1,[],digits "1222"⟩,
    ⟨2,[(14,digits "2212012121"), (14,digits "121212020200121212122")],digits "20020200"⟩,
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨0,[],digits "200212200020"⟩,
    ⟨1,[],digits "20020201222"⟩]
  | 8 => track 12 (digits "200212201220200212201220202020202")
      [(18,digits "20202020122020"),
      (18,digits "12120012121220"),
      (18,digits "00121212201212"),
      (18,digits "22202121212122"),
      (18,digits "2120021201212"),
      (18,digits "21212212121200"),
      (18,digits "20212002120121"),
      (18,digits "20201220202020"),
      (18,digits "2202121222012"),
      (18,digits "12212122012201"),
      (18,digits "21201220122012"),
      (18,digits "02121221201220"),
      (18,digits "22202121212121"),
      (18,digits "22121202012220"),
      (18,digits "0001220021212"),
      (18,digits "01220122001212"),
      (18,digits "00021221212121"),
      (18,digits "21201212012212"),
      (18,digits "1212122000202")]
    [
    ⟨3,[],digits "2002121221"⟩,
    ⟨1,[],digits "2002122001"⟩,
    ⟨1,[],digits "2002122001"⟩,
    ⟨1,[],digits "20020200"⟩,
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨2,[(14,digits "2212012121"), (14,digits "121212020200121212122")],digits "20020200"⟩,
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨0,[],digits "200212200020"⟩,
    ⟨1,[],digits "20020201222"⟩]
  | 9 => track 13 (digits "200212201220200212201220202020202")
      [(14,digits "12020012121"),
      (14,digits "01221212200"),
      (14,digits "12201222220"),
      (14,digits "2121212200"),
      (14,digits "12121212121"),
      (14,digits "20212002122"),
      (14,digits "20202122212"),
      (14,digits "01220121202"),
      (14,digits "20212220212"),
      (14,digits "12121202000"),
      (14,digits "12012120002"),
      (14,digits "02012221212"),
      (14,digits "20202120021"),
      (14,digits "02122000202"),
      (14,digits "01212121220"),
      (14,digits "21212012201"),
      (14,digits "12222120012"),
      (14,digits "0202021212"),
      (14,digits "12201212020"),
      (14,digits "01212212121"),
      (14,digits "22202122220"),
      (14,digits "12121201220"),
      (14,digits "12020202120"),
      (14,digits "2120021212")]
    [
    ⟨3,[],digits "2002121221"⟩,
    ⟨1,[],digits "2002122001"⟩,
    ⟨1,[],digits "2002122001"⟩,
    ⟨1,[],digits "20020200"⟩,
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨2,[(14,digits "2212012121"), (14,digits "121212020200121212122")],digits "20020200"⟩,
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨0,[],digits "200212200020"⟩,
    ⟨1,[],digits "20020201222"⟩]
  | 10 => track 14 (digits "200212201220200212201220202020202")
      [(18,digits "01221201220200"),
      (18,digits "0122021221212"),
      (18,digits "2121200012200"),
      (18,digits "21221200002122"),
      (18,digits "12200212012121"),
      (18,digits "20202020200122"),
      (18,digits "12200212122120"),
      (18,digits "1221212121212"),
      (18,digits "002122020212"),
      (18,digits "00122000122021"),
      (18,digits "2020012120202"),
      (18,digits "12200212122121"),
      (18,digits "21212220212122"),
      (18,digits "2021221212020"),
      (18,digits "21212000122002"),
      (18,digits "0212012201220"),
      (18,digits "01212000212212"),
      (18,digits "22220212012120"),
      (18,digits "12212121212200")]
    [
    ⟨3,[],digits "2002121221"⟩,
    ⟨1,[],digits "2002122001"⟩,
    ⟨1,[],digits "2002122001"⟩,
    ⟨1,[],digits "20020200"⟩,
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨2,[(14,digits "2212012121"), (14,digits "121212020200121212122")],digits "20020200"⟩,
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨0,[],digits "200212200020"⟩,
    ⟨1,[],digits "20020201222"⟩]
  | 11 => track 15 (digits "200212201220200212201220202020202")
      [(18,digits "20200202122220"),
      (18,digits "20020201220122"),
      (18,digits "21212020002020"),
      (18,digits "0212122221200"),
      (18,digits "2020122220122"),
      (18,digits "2012201220122"),
      (18,digits "12012120122012"),
      (18,digits "02021212121212"),
      (18,digits "00202020202"),
      (18,digits "02002020202012"),
      (18,digits "2202020202020"),
      (18,digits "20121212122202"),
      (18,digits "22020212012121"),
      (18,digits "22021221200212"),
      (18,digits "21212000122002"),
      (18,digits "0212012201220"),
      (18,digits "01212000212212"),
      (18,digits "22220212012120"),
      (18,digits "12212121212200")]
    [
    ⟨3,[],digits "2002121221"⟩,
    ⟨1,[],digits "2002122001"⟩,
    ⟨1,[],digits "2002122001"⟩,
    ⟨1,[],digits "20020200"⟩,
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨2,[(14,digits "2212012121"), (14,digits "121212020200121212122")],digits "20020200"⟩,
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨0,[],digits "200212200020"⟩,
    ⟨1,[],digits "20020201222"⟩]
  | 12 => track 16 (digits "200212201220200212201220202020202")
      [(18,digits "02000021221201"),
      (18,digits "12220122002122"),
      (18,digits "12201220012120"),
      (18,digits "2020212002122"),
      (18,digits "22021212220212"),
      (18,digits "1221200002122"),
      (18,digits "2122120020202"),
      (18,digits "02121212002122"),
      (18,digits "012122121212"),
      (18,digits "0121212122012"),
      (18,digits "20202020021221"),
      (18,digits "12200212122121"),
      (18,digits "21212220212122"),
      (18,digits "2021221212020"),
      (18,digits "21212000122002"),
      (18,digits "0212012201220"),
      (18,digits "01212000212212"),
      (18,digits "22220212012120"),
      (18,digits "12212121212200")]
    [
    ⟨3,[],digits "2002121221"⟩,
    ⟨1,[],digits "2002122001"⟩,
    ⟨1,[],digits "2002122001"⟩,
    ⟨1,[],digits "20020200"⟩,
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨2,[(14,digits "2212012121"), (14,digits "121212020200121212122")],digits "20020200"⟩,
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨0,[],digits "200212200020"⟩,
    ⟨1,[],digits "20020201222"⟩]
  | 13 => track 17 (digits "200212201220200212201220202020202")
      [(18,digits "120202122120"),
      (18,digits "212221212222"),
      (18,digits "20202122012122"),
      (18,digits "21201212002122"),
      (18,digits "212020202120"),
      (18,digits "20122020212012"),
      (18,digits "12121200212212"),
      (18,digits "12120021212121"),
      (18,digits "12201212212121"),
      (18,digits "20121212122012"),
      (18,digits "20202020021221"),
      (18,digits "12200212122121"),
      (18,digits "21212220212122"),
      (18,digits "2021221212020"),
      (18,digits "21212000122002"),
      (18,digits "0212012201220"),
      (18,digits "01212000212212"),
      (18,digits "22220212012120"),
      (18,digits "12212121212200")]
    [
    ⟨3,[],digits "2002121221"⟩,
    ⟨1,[],digits "2002122001"⟩,
    ⟨1,[],digits "2002122001"⟩,
    ⟨1,[],digits "20020200"⟩,
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨2,[(14,digits "2212012121"), (14,digits "121212020200121212122")],digits "20020200"⟩,
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨0,[],digits "200212200020"⟩,
    ⟨1,[],digits "20020201222"⟩]
  | 14 => track 18 (digits "200212201220200212201220202020202")
      [(18,digits "2121212020202"),
      (18,digits "12121202020212"),
      (18,digits "12200000020202"),
      (18,digits "22012220122002"),
      (18,digits "2201222121222"),
      (18,digits "2001212012120"),
      (18,digits "12020012120200"),
      (18,digits "21212121220212"),
      (18,digits "002120202120"),
      (18,digits "00122000212212"),
      (18,digits "20200121202020"),
      (18,digits "22002121221212"),
      (18,digits "12122202121220"),
      (18,digits "021221212020"),
      (18,digits "21212000122002"),
      (18,digits "0212012201220"),
      (18,digits "01212000212212"),
      (18,digits "22220212012120"),
      (18,digits "12212121212200")]
    [
    ⟨3,[],digits "2002121221"⟩,
    ⟨1,[],digits "2002122001"⟩,
    ⟨1,[],digits "2002122001"⟩,
    ⟨1,[],digits "20020200"⟩,
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨2,[(14,digits "2212012121"), (14,digits "121212020200121212122")],digits "20020200"⟩,
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨0,[],digits "200212200020"⟩,
    ⟨1,[],digits "20020201222"⟩]
  | 15 => track 19 (digits "200212201220200212201220202020202")
      [(18,digits "22202121212020"),
      (18,digits "212002122012"),
      (18,digits "22020212222021"),
      (18,digits "00212212012121"),
      (18,digits "20202020200122"),
      (18,digits "20212122021212"),
      (18,digits "2020012121212"),
      (18,digits "21212121220212"),
      (18,digits "002120202120"),
      (18,digits "00122000212212"),
      (18,digits "20200121202020"),
      (18,digits "22002121221212"),
      (18,digits "12122202121220"),
      (18,digits "021221212020"),
      (18,digits "21212000122002"),
      (18,digits "0212012201220"),
      (18,digits "01212000212212"),
      (18,digits "22220212012120"),
      (18,digits "12212121212200")]
    [
    ⟨3,[],digits "2002121221"⟩,
    ⟨1,[],digits "2002122001"⟩,
    ⟨1,[],digits "2002122001"⟩,
    ⟨1,[],digits "20020200"⟩,
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨2,[(14,digits "2212012121"), (14,digits "121212020200121212122")],digits "20020200"⟩,
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨0,[],digits "200212200020"⟩,
    ⟨1,[],digits "20020201222"⟩]
  | 16 => track 21 (digits "200212201220202020202")
      [(18,digits "2012221212000"),
      (18,digits "2202122212002"),
      (18,digits "2221212002020"),
      (18,digits "220122012120"),
      (18,digits "1212120200212"),
      (18,digits "2201220200202"),
      (18,digits "2012121202001"),
      (18,digits "0202121222202"),
      (18,digits "0122212121212"),
      (18,digits "2012212122121"),
      (18,digits "2121212121212"),
      (18,digits "1220121212020"),
      (18,digits "2201220021221"),
      (18,digits "2212012121212"),
      (18,digits "2000122002120"),
      (18,digits "20122012200"),
      (18,digits "1212000212212"),
      (18,digits "2222021201212"),
      (18,digits "2122121212122")]
    [
    ⟨2,[],digits "2002121221"⟩,
    ⟨1,[],digits "2002122001"⟩,
    ⟨1,[],digits "2002122001"⟩,
    ⟨1,[],digits "20020200"⟩,
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨2,[(14,digits "2212012121"), (14,digits "121212020200121212122")],digits "20020200"⟩,
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨0,[],digits "200212200020"⟩,
    ⟨1,[],digits "20020201222"⟩]
  | 17 => track 23 (digits "200212201220202020202")
      [(18,digits "2122212122121"),
      (18,digits "2012201220002"),
      (18,digits "2120001220002"),
      (18,digits "2020020202021"),
      (18,digits "0202121212121"),
      (18,digits "2122002122020"),
      (18,digits "2122021221212"),
      (18,digits "2202122121212"),
      (18,digits "0212012121220"),
      (18,digits "2122120021221"),
      (18,digits "1202020202020"),
      (18,digits "21221212200"),
      (18,digits "2220212122012"),
      (18,digits "1221212020122"),
      (18,digits "1200012200212"),
      (18,digits "120122012200"),
      (18,digits "1212000212212"),
      (18,digits "2222021201212"),
      (18,digits "2122121212122")]
    [
    ⟨2,[],digits "2002121221"⟩,
    ⟨1,[],digits "2002122001"⟩,
    ⟨1,[],digits "2002122001"⟩,
    ⟨1,[],digits "20020200"⟩,
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨2,[(14,digits "2212012121"), (14,digits "121212020200121212122")],digits "20020200"⟩,
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨0,[],digits "200212200020"⟩,
    ⟨1,[],digits "20020201222"⟩]
  | _ => track 25 (digits "200212201220202020202")
      [(18,digits "0121212020212"),
      (18,digits "2120012122012"),
      (18,digits "2020202000122"),
      (18,digits "0202002120021"),
      (18,digits "0121212020021"),
      (18,digits "0021221212220"),
      (18,digits "2122021221212"),
      (18,digits "2202122121212"),
      (18,digits "0212012121220"),
      (18,digits "2122120021221"),
      (18,digits "1202020202020"),
      (18,digits "21221212200"),
      (18,digits "2220212122012"),
      (18,digits "1221212020122"),
      (18,digits "1200012200212"),
      (18,digits "120122012200"),
      (18,digits "1212000212212"),
      (18,digits "2222021201212"),
      (18,digits "2122121212122")]
    [
    ⟨2,[],digits "2002121221"⟩,
    ⟨1,[],digits "2002122001"⟩,
    ⟨1,[],digits "2002122001"⟩,
    ⟨1,[],digits "20020200"⟩,
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨2,[(14,digits "2212012121"), (14,digits "121212020200121212122")],digits "20020200"⟩,
    ⟨1,[],digits "202121"⟩,
    ⟨1,[],digits "1220"⟩,
    ⟨0,[],digits "200212200020"⟩,
    ⟨1,[],digits "20020201222"⟩]

private theorem run0 : device.passage 0 (route 0)=true := by
  decide +kernel

private theorem run1 : device.passage 1 (route 1)=true := by
  decide +kernel

private theorem run2 : device.passage 3 (route 2)=true := by
  decide +kernel

private theorem run3 : device.passage 4 (route 3)=true := by
  decide +kernel

private theorem run4 : device.passage 6 (route 4)=true := by
  decide +kernel

private theorem run5 : device.passage 7 (route 5)=true := by
  decide +kernel

private theorem run6 : device.passage 9 (route 6)=true := by
  decide +kernel

private theorem run7 : device.passage 11 (route 7)=true := by
  decide +kernel

private theorem run8 : device.passage 12 (route 8)=true := by
  decide +kernel

private theorem run9 : device.passage 13 (route 9)=true := by
  decide +kernel

private theorem run10 : device.passage 14 (route 10)=true := by
  decide +kernel

private theorem run11 : device.passage 15 (route 11)=true := by
  decide +kernel

private theorem run12 : device.passage 16 (route 12)=true := by
  decide +kernel

private theorem run13 : device.passage 17 (route 13)=true := by
  decide +kernel

private theorem run14 : device.passage 18 (route 14)=true := by
  decide +kernel

private theorem run15 : device.passage 19 (route 15)=true := by
  decide +kernel

private theorem run16 : device.passage 21 (route 16)=true := by
  decide +kernel

private theorem run17 : device.passage 23 (route 17)=true := by
  decide +kernel

private theorem run18 : device.passage 25 (route 18)=true := by
  decide +kernel

private theorem pass (i : Fin 19) : device.passage (pos i.val) (route i)=true := by
  have u : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 := by
    exact (by decide +kernel : ∀i : Fin 19,i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18) i
  rcases u with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact run0
  · exact run1
  · exact run2
  · exact run3
  · exact run4
  · exact run5
  · exact run6
  · exact run7
  · exact run8
  · exact run9
  · exact run10
  · exact run11
  · exact run12
  · exact run13
  · exact run14
  · exact run15
  · exact run16
  · exact run17
  · exact run18

private theorem done (i : Fin 19) :
    device.outgoing (pos i.val) (if i.val=0 then 2 else pos (i.val-1)+2) (route i)=true := by
  decide +revert +kernel

theorem used (i : Nat) (h : i<19) :
    sensor.Gives (pos i) (if i=0 then 2 else pos (i-1)+2) := by
  intro x s n hn input load
  exact device.transfer begin_ok (pass ⟨i,h⟩) (done ⟨i,h⟩) hn input load

end Weight.Range.Sparse
end Field.Pair.Prime
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
