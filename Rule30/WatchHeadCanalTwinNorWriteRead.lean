import Rule30.WatchHeadCanalTwinNorWrite

/-! Every mode uses the same three head sites. The two append sites
on a later row give occupancy and payload respectively. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.Write
open Rule30.CyclicScan
open Twin (Bits Update after)
open ForwardLoom.Braid (view view_run)
open Routing.Op (readied)
open Two.Feedback
open Five.Maps (Key applyKey)
open Packet (Has evolve)
open Plan.Packed (join)
open Compass.Pulse (Word)
set_option Elab.async false

def letter (a : Bool) : Word := [!a,a,false]

def consumed (m : Mode) (z : Bits) : Word :=
  if m=drain then [false,false,false]
  else letter (if m=send then !z.2 else decide (m=one))

def appended (m : Mode) (z : Bits) : Word :=
  if m=drain then [] else [if m=send then !z.2 else decide (m=one)]

def heads (x : Row) : Word :=
  [run x 23 (-8),run x 26 (-9),run x 31 (-13)]

def appendAt (x : Row) : Word :=
  Tag.slot (run x 53 (-26)) (run x 53 (-21))

def word (k : Key) (s : Five.State) :=
  join 1 19 (Five.Maps.first k) (Five.packet s)

theorem headTest : ∀m : Mode,∀a b : Bool,
    let w := word (first m) (Twin.take (a,b))
    [(evolve w 5).testBit 13,(evolve w 8).testBit 9,(evolve w 13).testBit 0]=
      consumed m (a,b) := by decide +kernel

theorem appendTest : ∀m : Mode,∀a b : Bool,
    let w := evolve (word (second m) (applyKey (first m) (Twin.take (a,b)))) 9
    Tag.slot (w.testBit 3) (w.testBit 8)=appended m (a,b) := by decide +kernel

variable {x y : Row} {z : Bits} {m : Mode} {f : Update}

theorem atKey {k : Key} {s : Five.State} (h : (Five.Device.key k).Live x y s) :
    Has x (-19) 27 (word k s) := by
  have l := h.base
  have v := (Five.Device.key k).safe
  change (Five.Maps.first k :: [140453]).all Control.Dense.safe=true at v
  rw [List.all_cons,Bool.and_eq_true] at v
  change Routing.Op.LeftEq x (Control.Dense.load (Five.Maps.first k :: [140453]) y) at l
  rw [Control.Dense.load] at l
  have b : Has x (-19) 19 (Five.Maps.first k) := (readied (Control.Dense.shielded v.1) l).1
  exact b.append h.data

theorem read (h : Twin.Station x (control m f y) z) : heads x=consumed m z := by
  have a := atKey (entered h).split.1
  have g := headTest m z.1 z.2
  dsimp only at g
  rw [(a.after (m:=17) 5 (by decide)) 13 (by decide),
    (a.after (m:=11) 8 (by decide)) 9 (by decide),
    (a.after (m:=1) 13 (by decide)) 0 (by decide)] at g
  simp only [after,view_run,view,←run_add] at g
  exact g

theorem append (h : Twin.Station x (control m f y) z) : appendAt x=appended m z := by
  have a := atKey (entered h).split.2.split.1
  have p (r : Row) : Recurrent.frame r 2=after r 26 (-12) := by
    funext i
    rw [Recurrent.frame,after,view]
    congr 1 <;> omega
  rw [show (Five.Device.key (first m)).cost=2 by rfl,p,Twin.combine] at a
  change Has _ (-19) 27 (word (second m) (applyKey (first m) (Twin.take z))) at a
  have g := appendTest m z.1 z.2
  dsimp only at g
  rw [(a.after (m:=9) 9 (by decide)) 3 (by decide),
    (a.after (m:=9) 9 (by decide)) 8 (by decide)] at g
  simp only [after,view_run,view,←run_add] at g
  exact g

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.Write
