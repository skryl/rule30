import Rule30.WatchHeadCanalTwinNorTagResult

/-! Four station modes. The two 26-tick keys expose the consumed
bits and append, preserving both live bits until the return map.
Any prescribed two-bit update can follow this pair of keys. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.Write
open Rule30.CyclicScan
open Twin (Bits Update after)
open ForwardLoom.Braid (view)
open Routing.Op (LeftEq Pins readied)
open Two.Feedback Two.Feedback.Control
open Five.Maps (Key applyKey)
set_option Elab.async false

abbrev Mode := Fin 4
def drain : Mode := 0
def zero : Mode := 1
def one : Mode := 2
def send : Mode := 3

def first (m : Mode) : Key := [3,1,0,2][m.val]!
def second (m : Mode) : Key := [0,1,8,2][m.val]!

def decode (m : Mode) (s : Five.State) : Bits :=
  let p : Nat := [[0,2,0,1,3],[2,0,3,1,0],[3,0,0,1,2],[1,2,0,3,0]][m.val]![s.val]!
  [(false,false),(false,true),(true,false),(true,true)][p]!

def work (m : Mode) (f : Update) :=
  (Five.Device.key (first m)).seq
    ((Five.Device.key (second m)).seq (Five.Device.map (fun s => Twin.place (f (decode m s)))))

def control (m : Mode) (f : Update) (y : Row) :=
  Twin.enter.load (Dense.load (work m f).tape ((Twin.leave true).load y))

theorem restore : ∀m : Mode,∀a b : Bool,
    decode m (applyKey (second m) (applyKey (first m) (Twin.take (a,b))))=(a,b) :=
  by decide +kernel

theorem size (m : Mode) (f : Update) : (work m f).tape.length=14 := by
  change (work m f).cost=14
  rw [work,Five.Device.cost_seq,Five.Device.cost_seq,Five.Device.cost_map]
  rfl

theorem action (m : Mode) (f : Update) (z : Bits) :
    (work m f).action (Twin.take z)=Twin.place (f z) := by
  rw [work,Five.Device.apply_seq,Five.Device.apply_seq,Five.Device.apply_map]
  change Twin.place (f (decode m (applyKey (second m) (applyKey (first m)
    (Twin.take (z.1,z.2))))))=_
  rw [restore]

variable {x y : Row} {z : Bits} {m : Mode} {f : Update}

theorem entered (h : Twin.Station x (control m f y) z) :
    (work m f).Live (after x 18 (-7)) ((Twin.leave true).load y) (Twin.take z) :=
  Twin.gather h.1 h.2

theorem returned (h : Twin.Station x (control m f y) z) :
    Five.Held (after x 200 (-91)) ((Twin.leave true).load y) (Twin.place (f z)) := by
  have a := (work m f).run (entered h)
  rw [size,action] at a
  have g (r : Row) : Recurrent.frame r 14=after r 182 (-84) := by
    funext i
    rw [Recurrent.frame,after,view]
    congr 1 <;> omega
  rw [g,Twin.combine] at a
  exact a

theorem step (h : Twin.Station x (control m f y) z) :
    Twin.Station (after x 209 (-99)) y (f z) := by
  have g := Twin.scatter (a:=(f z).1) (b:=(f z).2) (s:=true) (y:=y) (returned h)
  rw [Twin.combine] at g
  exact g

theorem preserves (m : Mode) (f : Update) {n : Nat} (h : Pins x n y) :
    Pins (control m f x) (308+n) (control m f y) := by
  have g := Routing.Op.preserve Twin.enterSafe
    (Dense.pins (work m f).safe (Routing.Op.preserve (Twin.leaveSafe true) h))
  rw [size,show Twin.enter.width=25 by rfl,show (Twin.leave true).width=17 by rfl,
    show 25+(19*14+(17+n))=308+n by omega] at g
  exact g

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.Write
