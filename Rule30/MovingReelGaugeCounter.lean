import Rule30.MovingReelGaugePass
import Rule30.CouplerBeaconFixed

/-!
Testing separately supplied activations of a compiled counter program.
The selection of those activations and their delivery to this receiver
are still external. The proof does not run them all on one board.
-/
namespace Rule30.MovingReel.Gauge
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Growth.Counter.Stop (detector)
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin
set_option maxRecDepth 7000
set_option maxHeartbeats 480000
open Coupler.Beacon (Safe slot advance next highOnly bit commandAt Fires fired)

def Receives (P u : Word) :=
  ∃k v,(machine P).state (false,u) k=(true,v) ∧ detector.eventually (startPass v)

variable {α : Type} (a : Alphabet α) (c : Controller α)
variable {w : List α} {u v : Word} {k : Nat}

theorem liveDark (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    (r : a.Represents c w u) (f : Safe c w)
    (d : ¬Halts (DoubleRelay.Bobbin.Track.step c) (·=[]) w)
    (y : (machine (a.program c)).state (false,u) k=(true,v)) :
    run (startPass v) (wireTime a) 5=true ∧ ¬detector.eventually (startPass v) := by
  have e := highOnly a c ne r f d k y
  refine ⟨propagated e,?_⟩
  have t : (reads v)[slot a]?=some true := by rw [reads,thin_tail];exact e
  exact fun h=>(report _).correct.mp h (List.mem_of_getElem? t)

theorem accepts (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    (r : a.Represents c w u) (f : Safe c w) :
    Receives (a.program c) u ↔ Halts (DoubleRelay.Bobbin.Track.step c) (·=[]) w := by
  constructor
  · rintro ⟨j,x,y,z⟩
    exact Classical.byContradiction (fun d=>(liveDark a c ne r f d y).2 z)
  rintro ⟨n,g⟩
  induction n generalizing w u with
  | zero => exact False.elim (a.active c r g)
  | succ n ih =>
    obtain ⟨h,t,p⟩ := activate a c ne (w:=w) (f 0 (a.active c r)) r
    by_cases e : kind c w=.halt
    · exact ⟨_,_,p.pass.register,p.alarm.correct.mpr e⟩
    obtain ⟨j,y,hj,vj⟩ := ih (next a c p.pass e) (fun i => f (i+1)) g
    exact ⟨_,_,advance p.pass.finish hj,vj⟩

variable {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m))

theorem twin :
    Receives (Twin.payload p) (Twin.word p s) ↔ Halts (Two.step p) (Two.stopped p) s := by
  obtain ⟨f,d⟩ := Twin.compact_correct p s
  exact (accepts _ _ (Twin.nonempty p) ((Twin.symbols m).represents _ (Twin.present s)) f).trans d

theorem fixed :
    Receives Twin.Fixed.P (Coupler.Beacon.raw p s) ↔ Halts (Two.step p) (Two.stopped p) s :=
  (twin Universal.program (Universal.initial p s)).trans (Universal.fixed p s)

theorem observed (e : ¬Halts (Two.step p) (Two.stopped p) s)
    (y : (machine Twin.Fixed.P).state (false,Coupler.Beacon.raw p s) k=(true,v)) :
    let t := wireTime Coupler.Beacon.board
    run (startPass v) t 5=true ∧ ¬detector.eventually (startPass v) ∧
    Fires Twin.Fixed.P (Coupler.Beacon.raw p s)
      (commandAt Coupler.Beacon.board Twin.Fixed.P (Coupler.Beacon.raw p s) k)
        (run (startPass v) t 5) := by
  obtain ⟨f,z⟩ := Twin.compact_correct Universal.program (Universal.initial p s)
  have r := Coupler.Beacon.board.represents (Twin.controller Universal.program)
    (Twin.present (Universal.initial p s))
  have d := mt (z.trans (Universal.fixed p s)).mp e
  have n := Twin.nonempty Universal.program
  have q := liveDark _ _ n r f d y
  dsimp only
  rw [q.1]
  exact ⟨rfl,q.2,fired _ y (highOnly _ _ n r f d k y)⟩

end Rule30.MovingReel.Gauge
