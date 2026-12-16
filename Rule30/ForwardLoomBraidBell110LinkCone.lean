import Rule30.ForwardLoomBraidBell110LinkRaw

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East.Link
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)
open Holly.Home (low pulse label rail)
open Rotor.Front.Pair.Compass (stock)

open Packet (evolve)
open Plan.Packed (join)

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8000 in
theorem plateOK : ∀a : Fin 65,∀b : Fin 128,
    let i := 128*a.val+b.val
    i<8226 → plate.testBit i=low (-8226+↑i) := by decide +kernel

theorem plateBit (i : Nat) (l : i<8226) : plate.testBit i=low (-8226+↑i) := by
  have q := plateOK ⟨i/128,by omega⟩ ⟨i%128,by omega⟩
  dsimp only at q
  rw [Nat.div_add_mod] at q
  exact q l

theorem priorOK : ∀j : Fin 30,
    prior.testBit j.val=returnRow.testBit (1883+j.val) := by decide +kernel

variable {x : Row} {p : Bool} {m v : Nat}

theorem Station.control (h : Station x p) : Has x (-9) 9 256 := by
  intro i l
  by_cases a : i<8
  · have q : ∀j : Fin 8,(256:Nat).testBit j.val=(0:Nat).testBit j.val := by decide
    have z := h.2.1 i a
    change (0:Nat).testBit i=x (-9+(0+↑i)) at z
    rw [Int.zero_add] at z
    exact (q ⟨i,a⟩).trans z
  rw [show i=8 by omega]
  exact (h.2.2.1 rfl).symm

theorem Station.begin (h : Station x p) : Has x (-1883) 1874 beginRow := by
  intro i l
  have z := (Prime.preCheck h (endsPanel _)).1 i l
  rw [view,show (-9:Int)+(-1874+↑i)= -1883+↑i by omega] at z
  exact z

theorem Station.launch (h : Station x p) (g : Has x 0 (10061+m) v) :
    Has (active x) (-8226) (18100+m) (Link.launch v) := by
  have z : Has x (-1883) (11944+m) (init v) := by
    have a := h.begin.append (h.control.append g)
    rw [show 1874+(9+(10061+m))=11944+m by omega] at a
    exact a
  have r : Has (active x) 0 (9874+m) (evolve (init v) 1005 >>> 60) := by
    intro i l
    have a := z.after 1005 (m:=9934+m) (by omega) (60+i) (by omega)
    rw [Nat.testBit_shiftRight,active,view,
      show (-818:Int)+(0+↑i)= -1883+↑(1005:Nat)+↑(60+i:Nat) by omega]
    exact a
  have w : Has (active x) (-8226) 8226 plate := by
    intro i l
    rw [(Prime.launch h).1 _ (by omega),panel,if_neg (by omega)]
    exact plateBit i l
  have a := w.append r
  rw [show 8226+(9874+m)=18100+m by omega] at a
  exact a

theorem Station.upper (h : Station x p) (g : Has x 0 (10061+m) v) :
    Has (face x) 0 m (Link.upper v) := by
  intro i l
  have z := (h.launch g).after 9050 (m:=m) (by omega) i l
  rw [←arrived,sample,view,show (824:Int)+(0+↑i)= -8226+↑(9050:Nat)+↑i by omega]
  exact z

theorem Station.control30 (h : Station x false) : Has (face x) (-30) 30 prior := by
  intro i l
  have g := h.postCheck.1 (1883+i) (by omega)
  rw [show (-1913:Int)+↑(1883+i:Nat)= -30+↑i by omega] at g
  exact (priorOK ⟨i,l⟩).trans g

theorem Station.returned (h : Station x false) (g : Has (face x) 0 10089 v) :
    Has (run x period) 0 10071 (reset v) := by
  intro i l
  have q := (h.control30.append g).after 24 (m:=10071) (by decide) i l
  rw [face,view_run,←run_add,view,show (6:Int)+(-30+↑(24:Nat)+↑i)=0+↑i by omega] at q
  exact q

end Rule30.ForwardLoom.Braid.Bell110Dock.East.Link
