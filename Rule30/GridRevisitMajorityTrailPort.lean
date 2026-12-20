import Rule30.GridRevisitMajorityTrailCheck

/-!
Initialization and a passive exit retaining the newest bit in negative polarity while conditioning the previous one.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage Field.Pair.BoundaryPulse
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Trail
variable {x y s : Tape} {n i j k : Nat} {a b c : Carry} {u v w : Trace}
open Field.Pair.Prime
open Field.Pair.Trio (Panel)

private def prior : List Hop := [
    ⟨1,[],digits "202121212"⟩,
    ⟨1,[],digits "12202122"⟩,
    ⟨1,[(14,digits "22120121212020202120")],digits "200212200021221200212212"⟩,
    ⟨1,[],digits "20020201220021221212"⟩,
    ⟨1,[],digits "202121220002122202"⟩,
    ⟨1,[],digits "1220012200012200"⟩,
    ⟨1,[(14,digits "22120121212020021201212121222")],digits "20021220002122120121212122020"⟩,
    ⟨1,[],digits "2002020122002122120020200212"⟩,
    ⟨1,[],digits "202121220002122221201222012"⟩,
    ⟨1,[],digits "1220012200021221202002120"⟩,
    ⟨1,[(14,digits "221201212120200212012121212121200212")],digits "20021220002122120121212122020021221212"⟩,
    ⟨1,[],digits "200202012200212212002020021221201220"⟩,
    ⟨1,[],digits "2021212200021222212012220122012120"⟩,
    ⟨1,[],digits "12200122000212212020021200212212"⟩,
    ⟨1,[(14,digits "221201212120200212012121212121200212212000")],digits "2002122000212212012121212202002122121212"⟩,
    ⟨1,[],digits "20020201220021221200202002122120122012"⟩,
    ⟨1,[],digits "202121220002122221201222012201212002"⟩,
    ⟨1,[],digits "12200122000212212020021200212212012"⟩,
    ⟨1,[(14,digits "2212012121202002120121212121212002122120002122")],digits "2002122000212212012121212202002122121212122001220"⟩,
    ⟨1,[],digits "2002020122002122120020200212212012201220122002"⟩]
private def maps : Fin 4 → List Hop
  | 0 => [
    ⟨1,[],digits "202121220002122221201222012"⟩,
    ⟨1,[],digits "2002122121200202020012121220212"⟩,
    ⟨1,[],digits "20021220012201220122120021222121222"⟩,
    ⟨1,[],digits "2002020021220002020122120001212"⟩,
    ⟨1,[],digits "200202001212020012122121220001220"⟩,
    ⟨2,[(14,digits "22120121220122021212220212012121212002120200")],digits "200122012201222012212001212201220"⟩,
    ⟨1,[],digits "2002122012212002120121212202021212212"⟩,
    ⟨2,[],digits "2021212121212202021212122220"⟩,
    ⟨1,[],digits "1220212212002122120122212"⟩,
    ⟨0,[],digits "200212200020202021220012201220002020"⟩,
    ⟨1,[],digits "2002020122212122000202002020202122"⟩,
    ⟨1,[],digits "202121212"⟩]
  | 1 => [
    ⟨1,[],digits "20212121220122001220122"⟩,
    ⟨1,[],digits "200212221201220202122220"⟩,
    ⟨2,[],digits "21201212121212"⟩,
    ⟨0,[],digits "20021220122120021212212"⟩,
    ⟨2,[],digits "202121212012"⟩,
    ⟨2,[(14,digits "221201212201222220212012")],digits "2002121212220"⟩,
    ⟨1,[],digits "2002122001220122"⟩,
    ⟨1,[],digits "20021220012201220"⟩,
    ⟨1,[],digits "20020200212200"⟩,
    ⟨1,[],digits "202121222021212"⟩,
    ⟨1,[],digits "1220021212212"⟩,
    ⟨0,[],digits "200212200020"⟩]
  | 2 => [
    ⟨1,[],digits "202121220002122202021212"⟩,
    ⟨1,[],digits "200212212120020201220122012"⟩,
    ⟨1,[],digits "20021220012201220200202020212"⟩,
    ⟨1,[],digits "20020200212200212212000202"⟩,
    ⟨1,[],digits "20020200121202001212020012120200"⟩,
    ⟨2,[(14,digits "2212012122012202121222021201212121220202020")],digits "2001220122012220122120021221212"⟩,
    ⟨1,[],digits "200212201221200212012121212121212"⟩,
    ⟨2,[],digits "202121212121220202120"⟩,
    ⟨1,[],digits "1220212212002122120"⟩,
    ⟨0,[],digits "200212200020202021220012201220"⟩,
    ⟨1,[],digits "2002020122212122000202002020"⟩,
    ⟨1,[],digits "202121212"⟩]
  | _ => [
    ⟨1,[],digits "20212121220121202020212"⟩,
    ⟨1,[],digits "20021222120122012212002122"⟩,
    ⟨2,[],digits "2120122000202020"⟩,
    ⟨0,[],digits "2002122012212002021212220"⟩,
    ⟨2,[],digits "20212122002122"⟩,
    ⟨2,[(14,digits "22120121220122221200121212")],digits "20020200212200"⟩,
    ⟨1,[],digits "200202001212020012"⟩,
    ⟨1,[],digits "20020200122020202122120"⟩,
    ⟨1,[],digits "20212121212121212122"⟩,
    ⟨1,[],digits "122021221212122012"⟩,
    ⟨0,[],digits "20021220002020202122002120"⟩,
    ⟨1,[],digits "20020201222"⟩]

set_option maxHeartbeats 26000000

private theorem init_ok : valid (marker 0) (register false) boot prior=true ∧
    charge prior=20 := by decide +kernel

private theorem out_ok (i : Fin 4) :
    valid (Field.Pair.label (output i)) (short i) emit (maps i)=true ∧
    charge (maps i)=13 := by decide +revert +kernel

theorem start : Panel (register false) (marker 0) (tape boot) 380 20 := by
  rw [←bootSpan,←init_ok.2]
  exact verify init_ok.1

theorem finish (i : Fin 4) :
    Panel (short i) (Field.Pair.label (output i)) (tape emit) 218 13 := by
  rw [←emitSpan,←(out_ok i).2]
  exact verify (out_ok i).1

end Trail

end Rule30.Grid.Revisit.Majority
