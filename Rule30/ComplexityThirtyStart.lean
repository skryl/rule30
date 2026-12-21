import Rule30.ComplexityThirtyData

/-! The first 594-ray field converts the initial register into a
forty-trit word. Thirty-three whole periods precede it. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan

namespace Field.Pair.Prime
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

set_option Elab.async false
set_option maxHeartbeats 48000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 65536

namespace Thirty
open Horizon

def stem : List Tile := [1,0,4,1,0,2,1,0,1,0,4,1,0,2,1,0,1,0,4,1,0,2,2]
def short := digits "2002020021220012122012201220202021202020"
private def path : List Hop := [
    ⟨1,[],digits "2002020001"⟩,
    ⟨1,[],digits "20212121"⟩,
    ⟨4,[(14,digits "22120121220122222021"), (14,digits "12121202020012121202020012122000"), (14,digits "012201221200012201221200012201221200012120")],digits "1222"⟩,
    ⟨1,[],digits "1222"⟩,
    ⟨0,[],digits "20021220002020"⟩,
    ⟨2,[(14,digits "22120121220122120020202020")],digits "200202001212000"⟩,
    ⟨1,[],digits "20020200122020202"⟩,
    ⟨1,[],digits "2021212121212121"⟩,
    ⟨1,[],digits "2002122212012202021"⟩,
    ⟨1,[],digits "2002020202122001220"⟩,
    ⟨3,[(14,digits "221201212201220212020012120202"), (14,digits "1212120202001212120202001220200121202002"), (14,digits "0122012212000122012212000122012212002020202120121212122")],digits "200212200021221202012202021"⟩,
    ⟨1,[],digits "2002122000212212012120200122002"⟩,
    ⟨1,[],digits "200202012200212212120202020202"⟩,
    ⟨2,[(14,digits "221201212201220212012120200212012202020202")],digits "20012201220122121212222212121"⟩,
    ⟨1,[],digits "2002122012212002021212220202121"⟩,
    ⟨1,[],digits "2002122002122121220122212002"⟩,
    ⟨1,[],digits "20021220012201221212202021222"⟩,
    ⟨1,[],digits "200202002122012200122012202"⟩,
    ⟨3,[(14,digits "22120121220122021212121212121212020201"), (14,digits "121212020200121212020200122020021221200212212121"), (14,digits "0122012212000122012212000122012212002020202020202120202120121")],digits "200212200021221201212020201220122012201"⟩,
    ⟨1,[],digits "2002122000212212012121212121212012220202"⟩,
    ⟨1,[],digits "20020201220021221200202002020012120200"⟩,
    ⟨2,[(14,digits "221201212201220212012120200212002121212120200121")],digits "20012201220122121200202012202121221202"⟩,
    ⟨2,[(14,digits "2212012122012212000012121201212020012120200122002")],digits "2002020021220012122012201220202021202020"⟩]

theorem first : Trio.Panel (register false) short (tape stem) 594 33 := by
  have e : valid short (register false) stem path=true := by decide +kernel
  exact Prime.verify e

end Thirty
end Field.Pair.Prime
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
