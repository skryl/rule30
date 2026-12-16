import Rule30.WatchHeadCanalTwinNorFIFOResult

import Rule30.CyclicScanTripEdit

/-! An independent timing bit and veto. Start with the ordinary
Trip outlet. Read a1b0 from the two live cells and two fixed bits.
The first five tape views lie inside two small finite cones. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.Dial
open Rule30.CyclicScan
open ForwardLoom.Braid (view view_run)
open Two.Feedback
open Routing.Op (readied)
open Packet (Has evolve)
open Plan.Packed (join)
open Meter.Thirteen
open Compass.Pulse (Word)
open Tag (slot)
set_option Elab.async false

def bits (p : Two.Data) : Twin.Bits := (!p.2,!p.1)
def Start (x : Row) (d : Int) (p : Two.Data) :=
  Twin.Station (view x (d+95)) (Trip.outlet d) (bits p)

def boot (x : Row) : Nat → Word
  | 0 => [!x 101,x 72,!x 105,x 70]
  | 1 => [x 71,x 104,x 73] ++ slot (x 100) (x 73)
  | 2 => slot (x 101) (x 103) ++ slot (!x 101) (!x 103) ++ [x 72,x 101] ++
      slot (!x 101) (x 73)
  | 3 => [x 73] ++ (if x 91 then [x 73,x 71,x 73,x 71] else []) ++
      slot (!x 90) (x 71) ++ (if x 93 then [x 73,x 71] else [])
  | _ => slot (x 89) (x 78) ++ [x 73] ++ (if x 91 then [x 78,x 73] else [])

def beginAt : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 20
  | _ => 22

def packed (p : Two.Data) :=
  join 1 25 Twin.enter.bits (ForwardLoom.Braid.Trio.stored (bits p).1 (bits p).2 true)

def key (p : Two.Data) := Write.word 2 (Twin.take (bits p))

variable {x : Row} {d : Int} {p : Two.Data}

theorem Start.front (h : Start x d p) : Has (view x d) 70 36 (packed p) := by
  have a := (readied Twin.enterSafe (y:=Control.Dense.load Trip.device.tape (Trip.prep d))
    h.1).1
  have b : Has (view x (d+95)) (-25) 36 (packed p) := a.append h.2
  intro i l
  have s := b i l
  rw [view,show d+95+(-25+↑i)=d+(70+↑i) by omega] at s
  exact s

set_option maxRecDepth 5000 in
theorem firstCode : Trip.device.tape=170973::Trip.device.tape.tail := by decide +kernel

theorem Start.key (h : Start x d p) : Has (run (view x d) 18) 69 27 (Dial.key p) := by
  have a := Twin.gather (y:=Control.Dense.load Trip.device.tape (Trip.prep d)) h.1 h.2
  have e := a.base
  rw [firstCode,Control.Dense.load] at e
  have s := Trip.device.safe
  rw [firstCode,List.all_cons,Bool.and_eq_true] at s
  have c : Has (Twin.after (view x (d+95)) 18 (-7)) (-19) 19 170973 :=
    (readied (Control.Dense.shielded s.1) e).1
  have l : Has (Twin.after (view x (d+95)) 18 (-7)) (-19) 27 (Dial.key p) := c.append a.data
  intro i u
  have t := l _ u
  rw [Twin.after,view_run,view,view,show d+95+(-7+(-19+↑i))=d+(69+↑i) by omega] at t
  rw [view_run]
  exact t

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.Dial
