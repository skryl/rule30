import Rule30.CopperChantPanel

/-! Mount the high input directly on the selected moving rank. Every rank to its east keeps its original calibration. -/
namespace Rule30.Copper.Chant
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
set_option Elab.async false
set_option maxRecDepth 4096

variable (q : Socket) (u : Word)

def stationAt : Int := q.ray-32+↑q.tick
def feed := lay (q.ray-32) 3 stock
def seed := stitch (q.original u) (feed q) q.ray q.tick
def line := stationAt q-41*↑(q.tick+1:Nat)

theorem rail (i : Int) (h : q.ray≤i) : seed q u i=q.original u i := upper _ _ _ _ _ h

theorem below (i : Int) (h : i<q.ray) :
    frame (seed q u) q.tick i=feed q i := lower _ _ _ _ _ h

theorem ready : Plate (run (seed q u) q.tick) (stationAt q) := by
  constructor
  · intro i
    rw [stationAt,show q.ray-32+↑q.tick-↑i=q.ray-32-↑i+↑q.tick by omega]
    exact (below q u _ (by omega)).trans (Queue.Tower.Sentry.Canal.lower _ _ _ i)
  intro i l
  rw [stationAt,show q.ray-32+↑q.tick+1+↑i=q.ray-32+1+↑i+↑q.tick by omega]
  change _=frame (seed q u) q.tick (q.ray-32+1+↑i)
  rw [below q u _ (by omega),feed,Queue.Tower.Sentry.Canal.upper]

theorem panel : Coupler.Panel (run (seed q u) (q.tick+1)) (stationAt q) :=
  (ready q u).tick.1

theorem wallAt : Lower (seed q u) (line q) 4 := rewound (panel q u).1

theorem header (i : Int) (h : 0≤i) : seed q u i=q.base i := by
  rw [rail _ _ _ (Int.le_trans q.east h)]
  exact q.clock.fixed _ _ h

theorem stable (i : Int) (h : 0≤i) : frame (seed q u) q.period i=seed q u i := by
  rw [Ruler.same (header q u) _ _ h,q.returns _ h,header _ _ _ h]

def reader : Clock where
  x := seed q u
  d := 0
  P := q.period
  E := age 0 u
  B j := Copper.locate (seed q u) 0 (line q) (q.period*2^j)
  H := stable q u
  L j := Copper.found (wallAt q u) (by have := q.east;unfold line stationAt;omega)
    (q.dyad j)

theorem loaded : Queue.Binary.Loaded (reader q u) q.prog := by
  unfold Queue.Binary.Loaded Queue.Binary.table
  apply List.ext_getElem
  · rw [List.length_ofFn]
  intro i h a
  rw [List.getElem_ofFn]
  change seed q u (0+↑i)=_
  rw [header _ _ _ (by omega),Socket.base,if_neg (by omega),
    show ((0:Int)+↑i).toNat=i by omega,List.getElem?_eq_getElem a]
  rfl

theorem tap {j : Nat} (h : j≤q.command) :
    (reader q u).tap (j+1)=q.clock.tap (j+1) := by
  have a := Coupler.Copy.ordered q h
  have z := q.clock.front (q.entry u) (j+1)
  rw [q.clock.add] at z
  exact ((reader q u).change _).unique (GuardMeet.transfer z
    (fun i l => rail q u i (by omega)))

end Rule30.Copper.Chant
