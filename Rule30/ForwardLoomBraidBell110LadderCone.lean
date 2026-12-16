import Rule30.ForwardLoomBraidBell110LadderMount

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East.Link.Ladder
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)
open Holly.Home (low pulse label rail)
open Rotor.Front.Pair.Compass (stock)
open Packet (evolve)
open Plan.Packed (join)

variable {x : Row} {m v : Nat}

theorem control (h : Live x true) : Has x (-9) 9 256 := by
  intro i l
  by_cases a : i<8
  · have q : ∀j : Fin 8,(256:Nat).testBit j.val=(0:Nat).testBit j.val := by decide
    have z := h.2.1 i a
    change (0:Nat).testBit i=x (-9+(0+↑i)) at z
    rw [Int.zero_add] at z
    exact (q ⟨i,a⟩).trans z
  rw [show i=8 by omega]
  exact h.2.2.symm

theorem begin (h : Live x true) : Has x (-1883) 1874 beginRow := by
  intro i l
  have z := h.preCheck.1 i l
  rw [view,show (-9:Int)+(-1874+↑i)= -1883+↑i by omega] at z
  exact z

theorem launch (h : Live x true) (g : Has x 0 (10061+m) v) :
    Has (active x) (-8226) (18100+m) (Link.launch v) := by
  have z : Has x (-1883) (11944+m) (Link.init v) := by
    have a := (begin h).append ((control h).append g)
    rw [show 1874+(9+(10061+m))=11944+m by omega] at a
    exact a
  have r : Has (active x) 0 (9874+m) (evolve (Link.init v) 1005 >>> 60) := by
    intro i l
    have a := z.after 1005 (m:=9934+m) (by omega) (60+i) (by omega)
    rw [Nat.testBit_shiftRight,active,view,
      show (-818:Int)+(0+↑i)= -1883+↑(1005:Nat)+↑(60+i:Nat) by omega]
    exact a
  have w : Has (active x) (-8226) 8226 plate := by
    intro i l
    rw [h.round.launch.1 _ (by omega),arm,if_neg (by omega)]
    exact plateBit i l
  have a := w.append r
  rw [show 8226+(9874+m)=18100+m by omega] at a
  exact a

theorem upper (h : Live x true) (g : Has x 0 (10061+m) v) :
    Has (face x) 0 m (Link.upper v) := by
  intro i l
  have z := (launch h g).after 9050 (m:=m) (by omega) i l
  rw [←arrived,East.sample,view,show (824:Int)+(0+↑i)= -8226+↑(9050:Nat)+↑i by omega]
  exact z

theorem control30 (h : Live x true) : Has (face x) (-30) 30 prior := by
  intro i l
  have g := h.postCheck.1 (1883+i) (by omega)
  rw [show (-1913:Int)+↑(1883+i:Nat)= -30+↑i by omega] at g
  exact (priorOK ⟨i,l⟩).trans g

theorem returned (h : Live x true) (g : Has (face x) 0 (18+m) v) :
    Has (run x period) 0 m (Link.reset v) := by
  intro i l
  have q := ((control30 h).append g).after 24 (m:=m) (by omega) i l
  rw [face,view_run,←run_add,view,show (6:Int)+(-30+↑(24:Nat)+↑i)=0+↑i by omega] at q
  exact q


end Rule30.ForwardLoom.Braid.Bell110Dock.East.Link.Ladder
