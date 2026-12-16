import Rule30.DoubleTapePentRadixTripleRead

/-! Two independently settable operands flow into the third gate.
Every intervention preserves the untouched western continuation. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Triple
open Hub (first shift replace)
open Three (Pin)
open Pair (bits digits Input)
open Fir (view)
open Recurrent (frame)

def OutA (x : Row) (i : Value) (o : Op) (y : Row) (u : Bool) :=
  Pin x 2402 (tapeB o y) first (giveA o.mix i u)
def InB (x : Row) (i : Value) (o : Op) (y : Row) (a v : Bool) :=
  Input x 1921 (Seven.stage afterB (tapeC o y)) (pickB i a) v
def OutB (x : Row) (i : Value) (o : Op) (y : Row) (a v : Bool) :=
  Pin x 1460 (tapeC o y) first (giveB i a v)
def InC (x : Row) (o : Op) (y : Row) (a b w : Bool) :=
  Input x 979 (Seven.stage (afterC o.gate) (Seven.close y)) (pickC o.gate a b) w
def OutC (x : Row) (o : Op) (y : Row) (a b w : Bool) :=
  Pin x 518 (Seven.close y) first (giveC o.gate a b w)

variable {x y : Row} {i : Value} {z : Int} {o : Op} {a b u v w : Bool}

theorem emit {post : Code} (g : Input x z (Seven.stage post y) i u)
    (len : cost post=61) (r : Value)
    (e : apply post (entry (Tally.target i u))=entry (Toggle.routeIn first r)) :
    Pin (run x 1025) (z-461) y first r := by
  have h := Held.step (a:=post) (y:=Toggle.gate y) (Tally.Contact.read g)
  rw [len,e] at h
  have p : frame (frame (view x (z+5)) 7) 61=view (run x 884) (z-403) := by
    rw [←Recurrent.frame_add]
    funext j
    rw [frame,Fir.view_run,view,view]
    congr 1 <;> omega
  rw [p] at h
  have q := Pin.enter (y:=y) (o:=first) (i:=r) h
  rwa [←run_add,show z-403-58=z-461 by omega] at q

theorem send {pre post : Code} (g : Pin x z (Pair.lane pre post v y) first i)
    (len : cost pre=53) (d : Bool) (j : Value)
    (e : apply pre (Three.output (shift i d))=entry j) :
    Input (run (replace x z d) 1016) (z-481) (Seven.stage post y) j v := by
  have h := Held.step (a:=pre) (y:=Tally.gate v (Seven.stage post y)) (g.taken d)
  rw [len,e] at h
  have q := Tally.emit (v:=v) (i:=j) (y:=Seven.stage post y) h
  have s (r : Row) : frame (frame (view (run r 93) (z-50)) 53) 18=
      view (run r 1016) (z-481+5) := by
    rw [←Recurrent.frame_add]
    funext k
    rw [frame,Fir.view_run,←run_add,view,view]
    congr 1 <;> omega
  rwa [s] at q

theorem InA.emit (g : InA x i o y u) : OutA (run x 1025) i o y u :=
  Triple.emit (post:=afterA) (y:=tapeB o y) g postA _ (outA o.mix i u)

theorem OutA.bit (g : OutA x i o y u) : x 2402=emitA o.mix i u :=
  (Pin.value g).trans (digits _ _ _).1

theorem OutA.send (g : OutA x i o y u) (d : Bool) :
    InB (run (replace x 2402 d) 1016) i o y d o.v := by
  apply Triple.send (z:=2402) (pre:=beforeB) (post:=afterB) (y:=tapeC o y) g preB d (pickB i d)
  rw [giveA,shifted]
  exact inB o.mix i d

theorem OutA.next (g : OutA x i o y u) :
    InB (run x 1016) i o y (emitA o.mix i u) o.v := by
  have h := g.send (emitA o.mix i u)
  have s := Pin.same g
  rw [giveA,(digits _ _ _).1] at s
  rwa [s] at h

theorem InB.emit (g : InB x i o y a v) : OutB (run x 1025) i o y a v :=
  Triple.emit (post:=afterB) (y:=tapeC o y) g postB _ (outB i a v)

theorem OutB.bit (g : OutB x i o y a v) : x 1460=emitB i v :=
  (Pin.value g).trans (digits _ _ _).1

theorem OutB.send (g : OutB x i o y a v) (d : Bool) :
    InC (run (replace x 1460 d) 1016) o y a d o.w := by
  apply Triple.send (z:=1460) (pre:=beforeC o.gate) (post:=afterC o.gate) (y:=Seven.close y)
    g (preC o.gate) d (pickC o.gate a d)
  rw [giveB,shifted]
  exact inC o.gate i a d

theorem OutB.next (g : OutB x i o y a v) :
    InC (run x 1016) o y a (emitB i v) o.w := by
  have h := g.send (emitB i v)
  have s := Pin.same g
  rw [giveB,(digits _ _ _).1] at s
  rwa [s] at h

theorem InC.emit (g : InC x o y a b w) : OutC (run x 1025) o y a b w :=
  Triple.emit (post:=afterC o.gate) (y:=Seven.close y) g (postC _) _ (outC o.gate a b w)

theorem OutC.bit (g : OutC x o y a b w) : x 518=emitC o.gate a b w :=
  (Pin.value g).trans (digits _ _ _).1

theorem OutC.send (g : OutC x o y a b w) (c : Bool) :
    Packet (run (replace x 518 c) 1107) y (bits a b c) := by
  have h := Pin.taken g c
  rw [giveC,shifted] at h
  exact Seven.Released.close (x:=replace x 518 c) (i:=bits a b c) h

theorem OutC.finish (g : OutC x o y a b w) :
    Packet (run x 1107) y (bits a b (emitC o.gate a b w)) := by
  have h := g.send (emitC o.gate a b w)
  have s := Pin.same g
  rw [giveC,(digits _ _ _).1] at s
  rwa [s] at h

end Rule30.HiddenTile.Holly.Home.Radix.Triple
