import Rule30.CompassBellApertureSevenSoundPortClashAlarm

/-! A literal computed output. At the test row, the west bit
is the conjunction of sites 6 and 7 and the east bit is site 8.
Site 7 becomes XNOR, then XOR. Four ticks later site 5 repeats
the XOR bit. After a tie the comparisons continue forever. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Clash
open Watched.Control.Seven.Edge Packet
open Sound.Port (West)
open Stride (lane lowerMany)

def left (x : Row) := x 6 && x 7
def right (x : Row) := x 8
def emission (x : Row) (j : Nat) := run x (date j+7) 7

structure Pins (x : Row) (a b : Bool) : Prop where
  west : left x=a
  east : right x=b
  same : run x 3 7=(!(a ^^ b))
  mark : run x 7 7=(a ^^ b)
  late : run x 11 5=(a ^^ b)

variable {m n j : Nat}

private def prefixBits (a b : Bool) := Plan.Packed.join 1 7 0x2d (bits a b)

private theorem area (l : j≤m) (h : j≤n) :
    Has (run (row m n) (date j)) (-6) 31 (prefixBits (decide (j=m)) (decide (j=n))) := by
  have w : Has (run (row m n) (date j)) (-6) 7 0x2d := by
    have a : ∀i : Fin 7,(0x2d:Nat).testBit i.val=Compare.base (-6+↑i.val-41*11) :=
      by decide +kernel
    intro i hi
    rw [prelude l h _ (by omega) (by omega)]
    exact a ⟨i,hi⟩
  exact w.append (snapshot l h)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem reading (l : j≤m) (h : j≤n) :
    Pins (run (row m n) (date j)) (decide (j=m)) (decide (j=n)) := by
  have tab : ∀a b : Bool, let z := prefixBits a b
    (z.testBit 12 && z.testBit 13)=a ∧ z.testBit 14=b ∧
    (evolve z 3).testBit 10=(!(a ^^ b)) ∧
    (evolve z 7).testBit 6=(a ^^ b) ∧
    (evolve z 11).testBit 0=(a ^^ b) := by decide +kernel
  obtain ⟨u,v,r,s,t⟩ := tab (decide (j=m)) (decide (j=n))
  have a := area l h
  rw [a 12 (by decide),a 13 (by decide)] at u
  rw [a 14 (by decide)] at v
  rw [(a.after (m:=11) 3 (by decide)) 10 (by decide)] at r
  rw [(a.after (m:=7) 7 (by decide)) 6 (by decide)] at s
  rw [(a.after (m:=1) 11 (by decide)) 0 (by decide)] at t
  exact ⟨u,v,r,s,t⟩

theorem beyond (h : m<j) : Pins (run (row m m) (date j)) false false := by
  have k := held (m:=m) (t:=date j) (by unfold date;omega)
  obtain ⟨z,hz,a⟩ := k.2
  rw [show date j%13=11 by unfold date;omega] at hz
  have tab : ∀w∈safe 11,(w.testBit 5 && w.testBit 6)=false ∧ w.testBit 7=false :=
    by decide +kernel
  obtain ⟨b,c⟩ := tab _ hz
  rw [a 5 (by decide),a 6 (by decide)] at b
  rw [a 7 (by decide)] at c
  have v := Spool.sealA (close m).2 (u:=date j+3-(date m+2)) (by unfold date;omega)
    (by unfold date;omega)
  rw [←run_add,show date m+2+(date j+3-(date m+2))=date j+3 by unfold date;omega,run_add] at v
  refine ⟨b,c,(v.2 rfl).2,?_,?_⟩
  · obtain ⟨r,g,s⟩ := (Stride.lockMore (u:=5) k 7 (by unfold date;omega)).2
    have e : ∀w∈safe 5,w.testBit 6=false := by decide +kernel
    exact (s 6 (by decide)).symm.trans (e _ g)
  obtain ⟨r,g,s⟩ := (Stride.lockMore (u:=9) k 11 (by unfold date;omega)).2
  have e : ∀w∈safe 9,w.testBit 4=false := by decide +kernel
  exact (s 4 (by decide)).symm.trans (e _ g)

theorem available (d : m=n ∨ (j≤m ∧ j≤n)) :
    Pins (run (row m n) (date j)) (decide (j=m)) (decide (j=n)) := by
  rcases d with rfl|⟨l,h⟩
  · by_cases l : j≤m
    · exact reading l l
    rw [decide_eq_false (by omega : j≠m)]
    exact beyond (by omega)
  exact reading l h

theorem gate (d : m=n ∨ (j≤m ∧ j≤n)) :
    emission (row m n) j=(decide (j=m) ^^ decide (j=n)) := by
  rw [emission,run_add]
  exact (available d).mark

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Clash
