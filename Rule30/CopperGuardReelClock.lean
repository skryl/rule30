import Rule30.CouplerDartQueue
import Rule30.CopperGuardReelSender
import Rule30.CompassQueueFlareClock
/-! Install one synchronized Fuse command, with the calibrated
dyadic return rays now derived from the actual waiting exterior.
The command date depends only on n. -/
namespace Rule30.Copper.GuardReel
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (word short crop)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 1300000
open GuardReed
open Packet (Has evolve)
open Plan.Packed (join)
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Ruler (frame)
open Queue.Fast (Clock Top)
open DoubleTape (Returns)
open Fuse (count epoch strobe current payload)
open Queue.Binary (age parse)
open Queue.Flare.Focus.Path (live)
variable (n : Nat) (a b : Bool)

def layout (n : Nat) : Socket where
  c := Dart.sample (count n)
  bound := 29-Dart.edge (count n)
  stop i h := Flag.quietEast _ (by change 29<Dart.edge (count n)+i;omega)
  pos := by have := Dart.below (count n);omega
  time := 640*Fuse.product n
  slack := 0
  links := Dart.links true n

def seed := (layout n).seed a b
def tick (n : Nat) := (layout n).time
def header (n : Nat) :=
  (layout n).upper+12-Dart.edge (count n)-↑(tick n)

theorem command : tick n=Dart.tick true n b := (Dart.together n b).symm

theorem strict : Queue.Flare.site 0<header n := by
  have z := Dart.below (count n)
  have u := (layout n).fits.1
  have v : (layout n).time≤(layout n).visit := by unfold Socket.visit Socket.contact;omega
  rw [header,Socket.upper,tick,show Queue.Flare.site 0=9 by decide]
  omega

theorem crown : Top (frame (seed n a b) (tick n)) (header n) Flag.raw := by
  intro j
  have z := Dart.below (count n)
  let i := header n+↑j+↑(tick n)
  have u : 0<i-(layout n).upper := by unfold i header;omega
  change run ((layout n).seed a b) (layout n).time i=_
  rw [Socket.installed,Socket.board,Beam.east,Socket.top _ _ _ _ (by omega),
    Dart.lane,if_pos u]
  change Flag.anchor (Dart.edge (count n)+(i-(layout n).upper))=_
  rw [show Dart.edge (count n)+(i-(layout n).upper)=12+↑j by unfold i header;omega,Flag.crown]

theorem literal : Top (seed n a b) (header n) Flag.raw := by
  let x := seed n a b
  let t := tick n
  let d := header n
  have h : Returns (frame x t) d 128 := Flag.topReturn (crown n a b)
  have u : Returns (frame x t) d t := by
    have w : 128∣t := by
      rw [show t=Dart.tick true n b from command n b,Dart.tick,Dart.stride,Nat.mul_assoc]
      exact Nat.dvd_mul_right ..
    obtain ⟨j,g⟩ := w
    intro i l
    have v := h.repeatAt j 0 i l
    rw [Nat.add_zero,Ruler.origin,←g] at v
    exact v
  have e : Edge.Finite (seed n a b) := (layout n).finite a b
  have w := Edge.previous (e.frame t) e u
  intro j
  rw [←w _ (by unfold d;omega)]
  exact crown n a b j

def unit : Clock where
  x := seed n a b
  d := header n
  P := 128
  E := age 0 (Fuse.input n a b)
  B j := (header n-inspect (Queue.Flare.site 0) (2^(7+j))).toNat
  H := Flag.topReturn (literal n a b)
  L j := by
    have h := interior (Queue.Flare.site 0) (2^(7+j))
    have z := strict n
    rw [show 128*2^j=2^(7+j) from (Nat.pow_add 2 7 j).symm,
      show header n-↑(header n-inspect (Queue.Flare.site 0) (2^(7+j))).toNat=
        inspect (Queue.Flare.site 0) (2^(7+j)) by omega]
    exact ((layout n).west a b).changed _

def sender := Coupler.FixedPair.scaled (unit n a b) (5*Dart.factor true n b) (Dart.odd true n b)

theorem loaded : Queue.Binary.Loaded (sender n a b) Flag.program := by
  rw [Queue.Binary.Loaded,Queue.Binary.table,show (Queue.Fast.raw Flag.program).length=18 by decide]
  have r : (List.ofFn fun i : Fin 18 => Flag.raw.testBit i.val)=Queue.Fast.raw Flag.program := by decide
  apply Eq.trans _ r
  apply congrArg List.ofFn
  funext i
  dsimp only [sender,Coupler.FixedPair.scaled,unit]
  exact literal n a b i.val

end Rule30.Copper.GuardReel
