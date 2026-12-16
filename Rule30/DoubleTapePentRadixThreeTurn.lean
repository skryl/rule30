import Rule30.DoubleTapePentRadixThree

/-! Independent replacement at each of three pin exposures on one
westbound flight. Each later pin is computed from the actual bits
accepted so far and the still pending input. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Three
open Recurrent (frame)
open Fir (view)
open Hub (shift replace)
open Toggle (Op routeIn gate afterGate)

structure Plan where
  a : Op
  b : Op
  c : Op

def word (i : Value) (a b c : Bool) := shift (shift (shift i a) b) c
def Plan.first (p : Plan) (i : Value) := p.a i
def Plan.second (p : Plan) (i : Value) := p.b (shift i (p.first i))
def Plan.third (p : Plan) (i : Value) :=
  p.c (shift (shift i (p.first i)) (p.second i))
def Plan.next (p : Plan) (i : Value) := word i (p.first i) (p.second i) (p.third i)

def endTape (y : Row) := load afterGate y
def feed (o : Op) (y : Row) := load (nextCode o) (gate y)
def tapeB (p : Plan) (y : Row) := feed p.c (endTape y)
def tapeA (p : Plan) (y : Row) := feed p.b (tapeB p y)
def stage (p : Plan) (y : Row) := load (startCode p.a) (gate (tapeA p y))
def last (p : Plan) (y : Row) := batch land (stage p y)
def circuit (p : Plan) (y : Row) := Launch (arm 5752 (last p y))
def Round (x : Row) (i : Value) (p : Plan) (y : Row) := Packet x (circuit p y) i
def Pin (x : Row) (z : Int) (y : Row) (o : Op) (i : Value) :=
  Toggle.Contact (view x (z-2)) y (routeIn o i)

def slotA (x : Row) := run x 61839
def slotB (x : Row) (a : Bool) := run (replace (slotA x) 3560 a) 2574
def slotC (x : Row) (a b : Bool) := run (replace (slotB x a) 2372 b) 2574
def write (x : Row) (a b c : Bool) := run (replace (slotC x a b) 1184 c) 2550

variable {x y : Row} {i : Value} {o r : Op} {p : Plan} {z : Int}

theorem Pin.enter (g : Packet (view x z) (gate y) (routeIn o i)) :
    Pin (run x 141) (z-58) y o i := by
  have h := Toggle.emit (y:=y) g
  have e : view (run (view x z) 141) (-60)=view (run x 141) (z-58-2) := by
    funext j
    rw [Fir.view_run,view,view,view]
    congr 1
    omega
  rwa [e] at h

theorem Pin.value (g : Pin x z y o i) : x z=o i := by
  have h := g.pin.trans (Toggle.atPin o i)
  rwa [view,show z-2+2=z by omega] at h

theorem Pin.same (g : Pin x z y o i) : replace x z (o i)=x := by
  funext j
  rw [replace,←g.value]
  split
  · rename_i e
    rw [e]
  rfl

theorem Pin.taken (g : Pin x z y o i) (v : Bool) :
    Held (view (run (replace x z v) 93) (z-50)) y (output (shift i v)) := by
  have h := g.read v
  have e : replace (view x (z-2)) 2 v=view (replace x z v) (z-2) := by
    funext j
    simp only [replace,view,show z-2+j=z ↔ j=2 by omega]
  have l (w : Row) : view (run (view w (z-2)) 93) (-48)=view (run w 93) (z-50) := by
    funext j
    rw [Fir.view_run,view,view,view]
    congr 1
    omega
  rwa [e,l,Packet,target_eq] at h

theorem Pin.forward (g : Pin x z (feed r y) o i) (v : Bool) :
    Pin (run (replace x z v) 2574) (z-1188) y r (shift i v) := by
  have h := Held.step (a:=nextCode r) (y:=gate y) (g.taken v)
  rw [next_cost,next_act] at h
  have e (w : Row) : frame (view (run w 93) (z-50)) 180=view (run w 2433) (z-1130) := by
    funext j
    rw [frame,Fir.view_run,←run_add,view,view]
    congr 1 <;> omega
  rw [e] at h
  have a := Pin.enter (y:=y) (o:=r) (i:=shift i v) h
  rwa [←run_add,show z-1130-58=z-1188 by omega] at a

theorem Round.signal (g : Round x i p y) :
    Launched (start x) 5752 (label i) (last p y) := by
  obtain ⟨a,b⟩ := launch (y:=arm 5752 (last p y)) g
  exact ⟨by decide,a,b⟩

theorem Round.arrival (g : Round x i p y) :
    Packet (view (run x 59241) 4752) (stage p y) (arrive (label i)) := by
  have v : Packet (frame (port (start x) 5752) 7) (stage p y) (arrive (label i)) :=
    landed (y:=stage p y) ⟨g.signal.receive.1,g.signal.receive.2⟩
  have e : frame (port (start x) 5752) 7=view (run x 59241) 4752 := by
    funext j
    rw [frame,port.actual,start,Fir.view_run,←run_add,Fir.view_run,←run_add,view,view,view]
    congr 1 <;> omega
  rwa [e] at v

theorem Round.first (g : Round x i p y) : Pin (slotA x) 3560 (tapeA p y) p.a i := by
  have h := Held.step (a:=startCode p.a) (y:=gate (tapeA p y)) g.arrival
  rw [start_cost,start_act] at h
  have e : frame (view (run x 59241) 4752) 189=view (run x 61698) 3618 := by
    funext j
    rw [frame,Fir.view_run,←run_add,view,view]
    congr 1 <;> omega
  rw [e] at h
  have a := Pin.enter (y:=tapeA p y) (o:=p.a) (i:=i) h
  rwa [←run_add] at a

theorem Round.second (g : Round x i p y) (a : Bool) :
    Pin (slotB x a) 2372 (tapeB p y) p.b (shift i a) :=
  Pin.forward (r:=p.b) (y:=tapeB p y) g.first a

theorem Round.third (g : Round x i p y) (a b : Bool) :
    Pin (slotC x a b) 1184 (endTape y) p.c (shift (shift i a) b) :=
  Pin.forward (r:=p.c) (y:=endTape y) (g.second a) b

theorem Round.written (g : Round x i p y) (a b c : Bool) :
    Packet (write x a b c) y (word i a b c) := by
  have h := (g.third a b).taken c
  rw [←target_eq p.c] at h
  have w := Held.step (a:=afterGate) (y:=y) h
  rw [Toggle.afterCost,Toggle.afterAction] at w
  have e (u : Row) : frame (view (run u 93) (1184-50)) 189=run u 2550 := by
    funext j
    rw [frame,Fir.view_run,←run_add,view]
    congr 1 <;> omega
  rwa [e] at w

theorem Round.uneditedB (g : Round x i p y) :
    slotB x (p.first i)=run x 64413 := by
  rw [slotB,Plan.first,g.first.same,slotA,←run_add]

theorem Round.uneditedC (g : Round x i p y) :
    slotC x (p.first i) (p.second i)=run x 66987 := by
  rw [slotC,Plan.second,(g.second (p.first i)).same,g.uneditedB,←run_add]

theorem Round.natural (g : Round x i p y) :
    write x (p.first i) (p.second i) (p.third i)=run x period := by
  rw [write,Plan.third,(g.third (p.first i) (p.second i)).same,g.uneditedC,←run_add]
  rfl

theorem Round.pins (g : Round x i p y) :
    run x 61839 3560=p.first i ∧ run x 64413 2372=p.second i ∧ run x 66987 1184=p.third i := by
  rw [←g.uneditedB,←g.uneditedC]
  exact ⟨g.first.value,(g.second _).value,(g.third _ _).value⟩

theorem Round.returns (g : Round x i p y) :
    Packet (run x period) y (p.next i) := by
  rw [←g.natural]
  exact g.written _ _ _

end Rule30.HiddenTile.Holly.Home.Radix.Three
