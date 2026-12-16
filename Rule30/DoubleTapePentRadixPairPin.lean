import Rule30.DoubleTapePentRadixPairPath

/-! The incoming data and the generated result are different single
cells. Each can be varied with the others and the suffix held fixed. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Pair
open Hub (first replace)
open Three (Pin)
open Fir (view)
open Recurrent (frame)

def Input (x : Row) (z : Int) (y : Row) (i : Value) (b : Bool) :=
  Tally.Contact (view x (z+5)) y i b
def InA (x : Row) (i : Value) (u v : Bool) (y : Row) :=
  Input x 2323 (Seven.stage afterA (secondTape v y)) (pickA i) u
def OutA (x : Row) (i : Value) (u v : Bool) (y : Row) :=
  Pin x 1742 (secondTape v y) first (giveA i u)
def InB (x : Row) (i : Value) (a v : Bool) (y : Row) :=
  Input x 1099 (Seven.stage afterB (Seven.close y)) (pickB i a) v
def OutB (x : Row) (i : Value) (a v : Bool) (y : Row) :=
  Pin x 518 (Seven.close y) first (giveB i a v)

variable {x y : Row} {i : Value} {u v a : Bool} {z : Int}

theorem Input.bit (g : Input x z y i v) : x z=v := by
  have h := (Tally.Contact.pins g).1
  rwa [view,show z+5+(-5)=z by omega] at h

theorem Input.set (g : Input x z y i v) (b : Bool) :
    Input (replace x z b) z y i b := by
  have h := Tally.Contact.set g b
  have e : replace (view x (z+5)) (-5) b=view (replace x z b) (z+5) := by
    funext j
    simp only [replace,view,show z+5+j=z ↔ j= -5 by omega]
  rwa [e] at h

theorem Input.emit {post : Code} (g : Input x z (Seven.stage post y) i v)
    (len : cost post=81) (r : Value)
    (e : apply post (entry (Tally.target i v))=entry (Toggle.routeIn first r)) :
    Pin (run x 1285) (z-581) y first r := by
  have h := Held.step (a:=post) (y:=Toggle.gate y) (Tally.Contact.read g)
  rw [len,e] at h
  have w : frame (frame (view x (z+5)) 7) 81=view (run x 1144) (z-523) := by
    rw [←Recurrent.frame_add]
    funext j
    rw [frame,Fir.view_run,view,view]
    congr 1 <;> omega
  rw [w] at h
  have q := Pin.enter (y:=y) (o:=first) (i:=r) h
  rwa [←run_add,show z-523-58=z-581 by omega] at q

theorem InA.bit (g : InA x i u v y) : x 2323=u := Input.bit g

theorem InA.set (g : InA x i u v y) (b : Bool) : InA (replace x 2323 b) i b v y :=
  Input.set g b

theorem InA.emit (g : InA x i u v y) : OutA (run x 1285) i u v y :=
  Input.emit (post:=afterA) (y:=secondTape v y) g lengths.2.1 _ (outA i u)

theorem OutA.bit (g : OutA x i u v y) : x 1742=left i u :=
  (Pin.value g).trans (digits _ _ _).1

theorem OutA.same (g : OutA x i u v y) : replace x 1742 (left i u)=x := by
  have h := Pin.same g
  rwa [giveA,(digits _ _ _).1] at h

theorem OutA.send (g : OutA x i u v y) (b : Bool) :
    InB (run (replace x 1742 b) 1367) i b v y := by
  have h := Pin.taken g b
  rw [firstTaken] at h
  have w := Held.step (a:=beforeB) (y:=Tally.gate v (Seven.stage afterB (Seven.close y))) h
  rw [lengths.2.2.1,inB] at w
  have q := Tally.emit (v:=v) (i:=pickB i b) (y:=Seven.stage afterB (Seven.close y)) w
  have e (r : Row) :
      frame (frame (view (run r 93) (1742-50)) 80) 18=view (run r 1367) (1099+5) := by
    rw [←Recurrent.frame_add]
    funext j
    rw [frame,Fir.view_run,←run_add,view,view]
    congr 1 <;> omega
  rwa [e] at q

theorem OutA.next (g : OutA x i u v y) : InB (run x 1367) i (left i u) v y := by
  have h := g.send (left i u)
  rwa [g.same] at h

theorem InB.bit (g : InB x i a v y) : x 1099=v := Input.bit g

theorem InB.set (g : InB x i a v y) (b : Bool) : InB (replace x 1099 b) i a b y :=
  Input.set g b

theorem InB.emit (g : InB x i a v y) : OutB (run x 1285) i a v y :=
  Input.emit (post:=afterB) (y:=Seven.close y) g lengths.2.2.2 _ (outB i a v)

theorem OutB.bit (g : OutB x i a v y) : x 518=right i v :=
  (Pin.value g).trans (digits _ _ _).1

theorem OutB.same (g : OutB x i a v y) : replace x 518 (right i v)=x := by
  have h := Pin.same g
  rwa [giveB,(digits _ _ _).1] at h

theorem OutB.send (g : OutB x i a v y) (b : Bool) :
    Packet (run (replace x 518 b) 1107) y (store i a b) := by
  have h := Pin.taken g b
  rw [secondTaken] at h
  exact Seven.Released.close (x:=replace x 518 b) (i:=store i a b) h

theorem OutB.finish (g : OutB x i a v y) : Packet (run x 1107) y (store i a (right i v)) := by
  have h := g.send (right i v)
  rwa [g.same] at h

end Rule30.HiddenTile.Holly.Home.Radix.Pair
