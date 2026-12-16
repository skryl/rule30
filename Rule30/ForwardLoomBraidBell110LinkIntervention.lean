import Rule30.ForwardLoomBraidBell110LinkFault

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East.Link
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)
open Holly.Home (low pulse label rail)
open Rotor.Front.Pair.Compass (stock)

theorem beforeWord : Has before (-7171) 24443 baseWord := by
  have z : Has (seed true) 0 (10061+10089) (bits true) := by
    intro i _
    rw [seed,entry,if_neg (by omega),if_neg (by omega),east,Int.zero_add]
    simp
  intro i l
  have r := ((begins true).launch (m:=10089) z).after 1873 (m:=24443) (by decide) i l
  rw [active,view_run,←run_add,view,
    show (-818:Int)+(-8226+↑(1873:Nat)+↑i)= -7171+↑i by omega] at r
  exact r

theorem flipDiff (i : Pin) (j : Int) : flip i j ≠ before j ↔ j=↑(site i) := by
  rw [flip]
  cases before j <;> simp

theorem kept (i : Pin) : Retained (flip i) := by
  intro j l
  rw [flip,decide_eq_false (by omega),Bool.xor_false]

theorem edited (i : Pin) : Has (flip i) (-7171) 24443 (patchWord i) := by
  intro j l
  rw [patchWord,Nat.testBit_xor,beforeWord j l,flip,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow]
  simp only [show 7171+site i=j ↔ (-7171:Int)+↑j=↑(site i) by omega]

theorem firstProbe (i : Pin) : Has (restored (flip i)) 0 10089 (firstWord i) := by
  intro j l
  have q := (edited i).after 7177 (m:=10089) (by decide) j l
  rw [restored,view,show (6:Int)+(0+↑j)= -7171+↑(7177:Nat)+↑j by omega]
  exact q

theorem echo (i : Pin) : Has (run (flip i) 7201) 0 (10061+10) (reset (firstWord i)) := by
  intro j l
  have z := ((kept i).prior.append (firstProbe i)).after 24 (m:=10071) (by decide) j l
  rw [restored,view_run,←run_add,view,
    show (6:Int)+(-30+↑(24:Nat)+↑j)=0+↑j by omega] at z
  exact z

theorem readTest {x : Row} {v n : Nat} (h : Has x 0 n v) (a : 5≤n) :
    read x=test v := by
  rw [read,test,h 2 (by omega),h 3 (by omega),h 4 (by omega)]
  rfl

theorem firstMiss (i : Pin) : Branch (flip i) :=
  ⟨kept i,(readTest (firstProbe i) (by decide)).trans (verified i).1⟩

theorem stopped (i : Pin) : Suppress (flip i) := by
  have g := (firstMiss i).again.upper (m:=10) (echo i)
  exact ⟨firstMiss i,(readTest g (by decide)).trans (verified i).2⟩

theorem suppresses (i : Pin) (t : Nat) :
    ¬Cert.detector.fires (history (flip i) t) ∧
    ¬Matches (fun u => history (flip i) u sensor) t :=
  ⟨(stopped i).noAlarm t,(stopped i).noMark t⟩

end Rule30.ForwardLoom.Braid.Bell110Dock.East.Link
