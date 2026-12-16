import Rule30.DoubleRelayFreshHeads
import Rule30.TwoFiveTripleDigit

/-!
A three-site contact before any ten-command station packet.
At four ticks to go, site −300 is low precisely for label zero.
Two ticks later site −301 singles out label two. In either of
these two cases site −303, with four ticks to go, is a live switch.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin
open Two.Feedback Rule30.Packet
open Rule30.Plan.Packed (join)
set_option Elab.async false

def act (b : Bool) : State := if b then 2 else 0
def toggle (x : Row) := Recurrent.toggle x (-303)

namespace Key
open Recurrent Control
abbrev Key := Five.Maps.Key
def first (k : Key) (s : Five.State) :=
  join 1 19 (Five.Maps.first k) (Five.packet s)
def second (k : Key) (s : Five.State) := join 1 19 140453 (evolve (first k s) 13)
def data (k : Key) (s : Five.State) := evolve (second k s) 9
def change (k : Key) (s : Five.State) := data k s ^^^ (1 <<< 9)
def index (k : Key) (s : Five.State) := 5*k.val+s.val
def space (k : Key) (s : Five.State) : Nat := [
  15,14,14,14,17,16,15,14,16,15,
  13,14,13,16,18,14,17,16,15,16,
  14,16,18,14,18,14,16,13,16,16,
  17,15,14,14,19,17,14,14,14,15,
  16,15,13,13,18][index k s]!
def width (k : Key) (s : Five.State) : Nat := [
  9,8,8,8,10,10,9,8,8,10,
  7,8,8,9,11,8,9,10,8,12,
  9,9,11,8,12,9,10,8,8,9,
  10,9,9,7,12,9,8,8,8,9,
  10,9,8,7,10][index k s]!
def left (k : Key) (s : Five.State) : String := [
  "33331","1133311","33331","33133","33331","33313","33313","33313","33331","33331",
  "33313","33133","33331","33331","33313","33331","31333","33331","33313","33331",
  "33331","31333","33313","1313311","33331","33313","33331","33331","33331","33331",
  "33331","33331","33313","33331","33313","33331","33133","33313","33331","33331",
  "33313","33331","33313","33313","33331"][index k s]!
def middle (k : Key) (s : Five.State) : String := [
  "333","333","333","333","333","333","11331","333","333","333",
  "333","333","333","333","333","333","333","11331","333","333",
  "333","333","333","333","333","333","31131","333","333","333",
  "333","333","333","333","333","333","333","333","333","31131",
  "333","333","333","333","333"][index k s]!
def right (k : Key) (s : Five.State) : String := [
  "","13","","31","","13","","13","","",
  "31","","","","31","","31","","","31",
  "31","31","","","","13","","31","","13",
  "","","31","","13","","31","31","31","",
  "","","","","13"][index k s]!


def probe (n a : Nat) (c : Bool) := (evolve (join 1 n a c.toNat) 2).testBit 9

set_option maxHeartbeats 8000000 in
private theorem checked (k : Key) (s : Five.State) :
    let a := Stride.parse (left k s)
    let b := Stride.parse (middle k s)
    Stride.elapsed a=13 ∧
    Stride.checkSteps (evolve (first k s) 13) (width k s) 27 (first k s) a=true ∧
    Stride.elapsed b=9 ∧
    Stride.checkSteps (data k s) (space k s) (19+width k s) (second k s) b=true :=
  by decide +revert +kernel

set_option maxHeartbeats 4000000 in
private theorem measured (k : Key) (s : Five.State) :
    let n := space k s
    let a := data k s
    let q := Five.Maps.applyKey k s
    13≤n ∧ a.testBit 12=decide (q≠encode 0) ∧
      ∀ c : Bool,probe n a c=decide (q=encode 2) := by decide +revert +kernel

set_option maxHeartbeats 6000000 in
private theorem switched (k : Key) (s : Five.State) (b : Bool)
    (h : Five.Maps.applyKey k s=encode (act b)) :
    let c := Stride.parse (right k s)
    let y := change k s
    (data k s).testBit 9=b ∧
      (∀ v : Bool,probe (space k s) y v=(!b)) ∧
      Stride.elapsed c=4 ∧
      Stride.checkSteps (Five.packet (encode (act (!b)))) 8 (space k s) y c=true :=
  by decide +revert +kernel

variable {x y : Row} {k : Key} {s : Five.State}

theorem openPacket (h : Five.Maps.Live x [k] y s) :
    Has (run (frame x 1) 9) (-10) (space k s) (data k s) := by
  have u := Five.Maps.safe k
  rw [Five.Maps.codes,List.all_cons,Bool.and_eq_true,List.all_cons,Bool.and_eq_true] at u
  obtain ⟨a,b⟩ := Five.Triple.ready h.data u.1 (y:=Dense.load [140453] y) h.base
  obtain ⟨l,g,m,t⟩ := checked k s
  have i := Stride.sound a g
  rw [l] at i
  have f : Has (frame x 1) 0 (width k s) (evolve (first k s) 13) := by
    intro j hj
    rw [i _ hj,frame]
    congr 1
    omega
  have c := (Five.Triple.ready f u.2.1 (y:=y) b).1
  have j := Stride.sound c t
  rw [m] at j
  exact j

private theorem observed {n a : Nat} {b : Bool} (l : 13≤n)
    (h : Has x (-10) n a) (p : ∀ c,probe n a c=b) : run x 2 1=b := by
  let c := x (-10+n)
  have u : Has x (-10+n) 1 c.toNat := by
    intro i g
    rw [show i=0 by omega,Int.natCast_zero,Int.add_zero]
    change c.toNat.testBit 0=c
    cases c <;> rfl
  have v := ((h.append u).after (m:=10) 2 (by omega)) 9 (by decide)
  exact v.symm.trans (p c)

theorem raw (h : Five.Maps.Live x [k] y s) :
    let r := run (frame x 1) 9
    let q := Five.Maps.applyKey k s
    r 2=decide (q≠encode 0) ∧ run r 2 1=decide (q=encode 2) := by
  obtain ⟨l,a,v⟩ := measured k s
  exact ⟨((openPacket h) 12 (by omega)).symm.trans a,observed l (openPacket h) v⟩

theorem gate {b : Bool} (h : Five.Maps.Live x [k] y s) (p : Five.Maps.applyKey k s=encode (act b)) :
    let r := run (frame x 1) 9
    r (-1)=b ∧ run (Recurrent.toggle r (-1)) 2 1=(!b) ∧
      Has (run (Recurrent.toggle r (-1)) 4) (-6) 8 (Five.packet (encode (act (!b)))) := by
  obtain ⟨a,v,l,c⟩ := switched k s b p
  have f := (measured k s).1
  have g := openPacket h
  have t := Recurrent.changed g 9
  have u := Stride.sound t c
  rw [l] at u
  exact ⟨(g 9 (by omega)).symm.trans a,observed f t v,u⟩

end Key
end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin
