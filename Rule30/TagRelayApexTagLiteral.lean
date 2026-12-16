import Rule30.TagRelayApexBeaconPrefix

/-! Fifteen actual sites at tick 2107 force the eleven-tick word on site −884 for every exterior. Every installed phase-five receiver supplies that same horizontal strip, including the four sites east of the sensor. -/
namespace Rule30.TagRelay.Apex.Tag.RowWord
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Fir (view)
open Rule30.Packet (Has agree evolve)
open Plan.Packed (join pack pack_lt pack_bit)
set_option Elab.async false

def detector : Detector where
  start := -894
  pattern := List.ofFn fun j : Fin 15 => (0x466f:Nat).testBit j.val
  nonempty := by
    intro e
    have l := congrArg List.length e
    rw [List.length_ofFn,List.length_nil] at l
    omega

theorem fires (x : Row) : detector.fires x ↔ Has x (-894) 15 0x466f := by
  simp only [Detector.fires,detector,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  constructor
  · intro h j l
    exact (h ⟨j,by rw [List.length_ofFn];exact l⟩).symm
  intro h i
  have l := i.isLt
  simp only [List.length_ofFn] at l
  exact (h i.val l).symm

set_option maxHeartbeats 4000000

private theorem finite : ∀w : Fin 64,∀i : Fin 11,
    (evolve (join 1 15 0x466f w.val) i.val).testBit (10-i.val)=(0x539:Nat).testBit i.val :=
  by decide +kernel

theorem forces {x : Row} {t : Nat} (g : detector.fires (run x t)) :
    ∀r : Nat,r<11 → run x (t+r) sensor=(0x539:Nat).testBit r := by
  let v (j : Nat) := run x t (-894+↑(15:Nat)+j)
  have a : Has (run x t) (-894+↑(15:Nat)) 6 (pack v 6) := by
    intro j l
    simp [pack_bit,l,v]
  have b := ((fires _).mp g).append a
  intro r l
  have q := b.after r (m:=11-r) (by omega) (10-r) (by omega)
  rw [←run_add,show (-894:Int)+↑r+↑(10-r:Nat)=sensor by unfold sensor;omega] at q
  exact q.symm.trans (finite ⟨pack v 6,pack_lt _ _⟩ ⟨r,l⟩)

variable {x y : Row} {n : Nat} {r : Receiver}

theorem exposed (g : Corridor x n 5) : Has (view x (-3064)) 0 3464 (packed 5) := by
  have a : Has x (-3064) 3064 preamble := by
    intro j l
    have k := g.1
    rw [g.2.1 _ (by change -1736-9*(n:Int)-2≤_;omega) (by omega)]
    exact low ⟨j,l⟩
  have b : Has x (-3064+↑(3064:Nat)) 400 (shot 5) := by
    intro j l
    rw [←samePulse]
    exact (g.2.2 j l).symm
  intro j l
  simpa only [view,Int.zero_add] using (a.append b) j l

set_option maxRecDepth 12000
set_option maxHeartbeats 80000000

private theorem checked : Sixteen.Ending.check 1385 (evolve (packed 5) 1445)
    1445 3464 (packed 5) 18446744073709551615 path5=true := by decide +kernel

private theorem correct : agree 15 (evolve (packed 5) 1445 >>> 1370) 0x466f=true := by
  decide +kernel

theorem launch (g : Ready x (route r n y) 5) (l : 148≤n) :
    detector.fires (run x 2107) := by
  have a := exposed (routed g l)
  have z := ((Sixteen.Ending.begin a).advance checked).1
  rw [fires]
  apply Packet.Has.replace (n:=15) _ (Nat.le_refl _) correct
  intro j h
  have b := z (1370+j) (by omega)
  rw [Nat.testBit_shiftRight,b,Ruler.frame,Fir.view_run,view,start,
    Fir.view_run,view,←run_add]
  congr 1 <;> omega

end Rule30.TagRelay.Apex.Tag.RowWord
