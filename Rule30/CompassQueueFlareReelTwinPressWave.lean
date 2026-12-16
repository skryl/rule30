import Rule30.CompassQueueFlareReelTwinPress

/-! The one-pair clear enters a canonical Flare wave after four ticks. Both alarms occur at fixed delays despite an unrestricted eastern continuation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Twin.Press

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Drift.Scan (yes date)
open Spool (first_step first_zero second_step second_zero)
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false

open Packet (Has evolve)
variable {f : Nat → Row} {d k m i j t r s : Nat} {x : Row}
open Latch (Pool Round)
variable {a b : Bool}

theorem west (h : Latch.Guard x 1) : Base (push x) 6 (44+39*7) := by
  intro i l
  rw [push,if_neg (by omega),if_neg (by omega)]
  exact h.1 i l

def bits (v : Nat) := Plan.Packed.join 1 14 0x2521 v

theorem packed (h : Latch.Guard x 1) :
    Has (push x) (-8) 26 (bits (word (push x) 6 12)) := by
  have e : ∀ i : Fin 14,(0x2521:Nat).testBit i.val=bit (44+39*7+(↑i.val-14)) := by
    decide +kernel
  have w : Has (push x) (-8) 14 0x2521 := by
    intro j l
    rw [west h _ (by omega),show -8+↑j-6=↑j-14 by omega]
    exact e ⟨j,l⟩
  exact w.append (m:=12) (fun i l => word_bit (push x) 6 l)

private theorem check : ∀ i : Fin 16,
    let z := evolve (bits (162+256*i.val)) 4
    (z >>> 13)%32=0 ∧ ∀j : Fin 7,z.testBit (6+j.val)=bit (40+↑j.val) := by decide +kernel

theorem launch (h : Latch.Guard x 1) : Wave (run (push x) 4) 9 0 := by
  have a : word (push x) 6 12%256=162 :=
    (Port.shrink _ _ 12 8 (by decide)).trans (local_bits h)
  have b : word (push x) 6 12<4096 := short ..
  have e := check ⟨word (push x) 6 12/256,by omega⟩
  dsimp only at e
  rw [show 162+256*(word (push x) 6 12/256)=word (push x) 6 12 by omega] at e
  have z := (packed h).after 4 (m:=18) (by decide)
  rw [Wave,show center 9 0=9 by decide]
  constructor
  · intro i l
    by_cases g : i<2
    · rw [Cut.baseRun (west h) 4 _ (by omega)];exact same (by unfold phase;omega)
    let j : Fin 7 := ⟨(i-2).toNat,by omega⟩
    have p := z (6+j.val) (by omega)
    rw [show -8+↑(4:Nat)+↑(6+j.val:Nat)=i by unfold j;dsimp;omega] at p
    rw [←p,e.2 j];exact same (by unfold j phase;dsimp;omega)
  rw [Cut.chip z (r:=13) (by decide) (by decide),e.1];rfl

theorem flightAt (h : Latch.Guard x 1) (t : Nat) :
    Wave (run (push x) (4+t)) (Flare.site 0) t := by
  rw [run_add];simpa only [Nat.zero_add] using (launch h).run t

theorem live_clock (h : Latch.Guard x 1) (l : t<21) : run (push x) t 2=clock (7+t) := by
  by_cases e : t<4
  · rw [Cut.baseRun (west h) _ _ (by omega),clock];exact same (by omega)
  obtain ⟨k,rfl⟩ : ∃k : Nat,t=4+k := ⟨t-4,by omega⟩
  by_cases g : k=16
  · subst k
    rw [Column.contact (flightAt h 16) (by decide)];rfl
  rw [Column.incoming (flightAt h k) (by unfold flightTime;omega),Column.idle,Column.offset,clock]
  exact same (by unfold Flare.site;omega)

theorem terminal (h : Latch.Guard x 1) :
    Full.detector.fires (run (push x) 20) ∧ run (push x) 21 2=false := by
  refine ⟨?_,Column.contact (flightAt h 17) (by decide)⟩
  have w := flightAt h 16
  rw [Wave,show center (Flare.site 0) 16=1 by decide] at w
  have a : ∀ i : Fin 32,(flight 16).testBit i.val=true →
      i.val.testBit 0=false ∧ i.val.testBit 1=false ∧ i.val.testBit 2=false := by decide +kernel
  have p := a ⟨word (run (push x) 20) 1 5,short ..⟩ w.2
  dsimp only at p
  rw [word_bit _ _ (show 0<5 by decide),word_bit _ _ (show 1<5 by decide),
    word_bit _ _ (show 2<5 by decide)] at p
  exact (Full.panel _).mpr p

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Twin.Press
