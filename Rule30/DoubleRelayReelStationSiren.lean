import Rule30.DoubleRelayReelStationWireTrial

/-! A literal four-site alphabet inside the stationary return. The send
port reads east to west. At the receive port the two ordinary values
have different codes, but 0110 still occurs exactly on an active pass. -/
namespace Rule30.DoubleRelay.Reel.Station.Siren
open HiddenTile HiddenTile.Holly.Home
open Fir (view_run)
open Routing.Op (readied)
open Rule30.Packet (Has evolve)
open Plan.Packed (join)
open CyclicScan.Twin (after)
open Nand (Pair)
open Feed (input Stream)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

abbrev Quad := Bool × Bool × Bool × Bool
def flag : Quad := (false,true,true,false)
def ordinary (b : Bool) : Quad := (b,false,false,false)
def send (x : Row) : Quad := (x (-42),x (-43),x (-44),x (-45))
def get (x : Row) : Quad := (x 20,x 21,x 22,x 23)
def early (x : Row) : Quad := (x (-32),x (-31),x (-30),x (-29))
def symbol (p : Pair) : Quad := if p.1 && p.2 then flag else ordinary p.1
def arrived (p : Pair) : Quad := if p.1 && p.2 then flag else (!p.1,p.1,false,false)
def spins (n : Nat) : Holly.Code := List.replicate n 0
def controls (n : Nat) := List.replicate n 327684++[280019]
def tail (y : Row) := cold (Nine.arm 1027 (Holly.batch Nine.land y))
def carrier (y : Row) := Holly.batch (controls 12) (tail y)
def color (p : Pair) := Holly.apply (spins 6) (phase p)
def signal (p : Pair) := evolve (join 1 19 327684 (Holly.data (color p))) 1

variable {x y : Row} {p : Pair} {c h : Bool} {f : Stream} {i : Nat}

theorem spinSafe : Holly.guard 327684=true := by
  have a := Holly.safe 0
  change (Holly.guard 327684 && true)=true at a
  simpa using a

theorem tone (g : Prepared x y p c h) :
    Holly.Held (Fir.view (run x 101) (-48)) (carrier (landing h y)) (color (input p c)) := by
  have a := Holly.Held.step (a:=spins 6) (y:=carrier (landing h y)) g.send
  have e : Recurrent.frame (after x 23 (-12)) (Holly.cost (spins 6)) =
      Fir.view (run x 101) (-48) := by
    funext j
    rw [Recurrent.frame,CyclicScan.Twin.after,show ForwardLoom.Braid.view=Fir.view by rfl,
      view_run,←run_add,Fir.view,Fir.view,show Holly.cost (spins 6)=6 by rfl]
    congr 1
    omega
  rwa [e] at a

theorem raw (g : Prepared x y p c h) :
    Has (run x 102) (-66) (17+Holly.width (color (input p c))) (signal (input p c)) := by
  have w := tone g
  have b : Has (Fir.view (run x 101) (-48)) (-19) 19 327684 :=
    (readied (Holly.shielded spinSafe) (y:=Holly.batch (controls 11) (tail (landing h y))) w.base).1
  have a := (b.append w.word).after (m:=17+Holly.width (color (input p c))) 1 (by omega)
  intro j l
  rw [signal,a j l,view_run,←run_add,Fir.view]
  congr 1
  omega

theorem sender (g : Prepared x y p c h) : send (run x 102)=symbol (input p c) := by
  have a := raw g
  have l : 8≤Holly.width (color (input p c)) :=
    (by decide +kernel : ∀z : Holly.Phase,8≤Holly.width z) _
  have bits (z : Pair) :
      ((signal z).testBit 24,(signal z).testBit 23,(signal z).testBit 22,
        (signal z).testBit 21)=symbol z := by
    obtain ⟨a,b⟩ := z
    decide +revert +kernel
  rw [←bits]
  exact Prod.ext (a 24 (by omega)).symm (Prod.ext (a 23 (by omega)).symm
    (Prod.ext (a 22 (by omega)).symm (a 21 (by omega)).symm))

theorem prior (g : Prepared x y high true h) : early (run x 75)=flag := by
  have a := Holly.Held.step (a:=spins 4) (y:=Holly.batch (controls 14) (tail (landing h y))) g.send
  have e : Recurrent.frame (after x 23 (-12)) (Holly.cost (spins 4))=Fir.view (run x 75) (-36) := by
    funext j
    rw [Recurrent.frame,CyclicScan.Twin.after,show ForwardLoom.Braid.view=Fir.view by rfl,
      view_run,←run_add,Fir.view,Fir.view,show Holly.cost (spins 4)=4 by rfl]
    congr 1
    omega
  rw [e] at a
  have z : Has (Fir.view (run x 75) (-36)) 0 9 352 := a.word
  exact Prod.ext (z 4 (by decide)).symm (Prod.ext (z 5 (by decide)).symm
    (Prod.ext (z 6 (by decide)).symm (z 7 (by decide)).symm))

theorem payload (g : Holly.Held (Fir.view x 14) y (arrives p)) : get x=arrived p := by
  have l : 10≤Holly.width (arrives p) := by clear g;obtain ⟨a,b⟩ := p;decide +revert +kernel
  have bits (z : Pair) :
      ((Holly.data (arrives z)).testBit 6,(Holly.data (arrives z)).testBit 7,
        (Holly.data (arrives z)).testBit 8,(Holly.data (arrives z)).testBit 9)=arrived z := by
    obtain ⟨a,b⟩ := z
    decide +revert +kernel
  rw [←bits p]
  exact Prod.ext (g.word 6 (by omega)).symm (Prod.ext (g.word 7 (by omega)).symm
    (Prod.ext (g.word 8 (by omega)).symm (g.word 9 (by omega)).symm))

theorem receiver (g : Prepared x y p c h) : get (run x 12205)=arrived (input p c) := by
  have a := CyclicScan.Shuttle.fly (d:=26) (y:=landing h y) g.send
  rw [CyclicScan.Twin.combine] at a
  exact payload (p:=input p c) (y:=landing h y) a

theorem sent (g : Prepared x y p c h) : send (run x 102)=flag ↔ run x 12 1=true := by
  rw [sender g,←g.active]
  exact (by decide +kernel : ∀a b : Bool,symbol (a,b)=flag ↔ phase (a,b)=0) _ _

theorem received (g : Prepared x y p c h) : get (run x 12205)=flag ↔ send (run x 102)=flag := by
  rw [receiver g,sender g]
  exact (by decide +kernel : ∀a b : Bool,arrived (a,b)=flag ↔ symbol (a,b)=flag) _ _

theorem channel (g : Live x f i p c) (k : Nat) :
    get (run x (period*k+12205))=flag ↔ send (run x (period*k+102))=flag := by
  rw [run_add,run_add x (period*k) 102]
  exact received (g.again k).ready

theorem receipt (g : Live x f i p c) (t : Nat) :
    watch x t ↔ ∃k,t=moment k ∧ get (run x (period*k+12205))=flag := by
  rw [g.heard]
  apply exists_congr
  intro k
  rw [channel g,marked,run_add,run_add x (period*k) 102,sent (g.again k).ready]

end Rule30.DoubleRelay.Reel.Station.Siren
