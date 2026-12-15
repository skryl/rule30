import Rule30.CompassQueueFlareClosed

/-! A seven-cell westward sender. The westernmost bit is data.
Six fixed neighbors suffice. The rest of the row to the east
is unrestricted, even in the proof of permanent rejection. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beacon.Relay
open Center.Reverse (word tail short crop)
open Center (word_bit)
open Rounds (Protected persist)

def Ready (x : Row) (n : Nat) := Base x (gate n) 18 ∧ word x (gate n+1) 6=2

variable {x : Row} {n : Nat}

theorem positive (h : Ready x n) (g : x (gate n)=true) :
    Wave (run x 6) (site n) 9 := by
  have a : Band x (gate n) 18 7 0x20 := ⟨h.1,by rw [word,h.2,g];decide⟩
  have b := a.next (show Valid 18 false 7 0x20 0x10000000000000001000 by decide +kernel)
  have c := b.next (show Valid 57 true 7 0x10000000000000001000
    0x1000000000000000100000000000 by decide +kernel)
  have d := c.next (show Valid 95 true 7 0x1000000000000000100000000000
    0x20000000000000000000 by decide +kernel)
  have e := d.next (show Valid 133 false 7 0x20000000000000000000
    0x100000000000000000000000000000 by decide +kernel)
  have f := e.next (show Valid 172 false 7 0x100000000000000000000000000000
    0x400000 by decide +kernel)
  have z := f.next (show Valid 211 false 7 0x400000
    0x40000000000000004000000000000 by decide +kernel)
  let a := gate n-2
  have r : Band (run x 6) a 250 7 0x40000000000000004000000000000 := by
    simpa only [show back false=0 from rfl,show back true=1 from rfl,Int.sub_zero,
      show gate n-1-1=gate n-2 by omega] using z
  have w : ∀ i : Fin 128,(0x40000000000000004000000000000:Nat).testBit i.val=true →
      i.val.testBit 0=bit 250 ∧ (flight 9).testBit ((i.val/2)%32)=true := by decide +kernel
  have y := w ⟨word (run x 6) a 7,short ..⟩ r.2
  dsimp only at y
  rw [word_bit _ _ (by decide),Int.natCast_zero,Int.add_zero,tail,crop] at y
  rw [Wave,show center (site n) 9=a+1 by unfold a center site gate;omega]
  constructor
  · intro i l
    by_cases u : i<a
    · rw [r.1 _ u];exact same (by unfold phase;omega)
    rw [show i=a by omega,y.1]
    exact same (by unfold phase;omega)
  exact y.2

set_option maxHeartbeats 1800000 in
theorem negative (h : Ready x n) (g : x (gate n)=false) :
    Protected (run x 2) n 2 := by
  have w : word x (gate n) 7=4 := by rw [word,h.2,g];rfl
  have v : word x (gate n) 9%128=4 := by
    rw [←w,←crop x (gate n) 7,←crop x (gate n) 8];exact (Nat.mod_mod_of_dvd _ (by decide : 2^7 ∣ (2:Nat)^8)).symm
  have a : Band x (gate n) 18 9
      0x10000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010 := by
    refine ⟨h.1,?_⟩
    have small : word x (gate n) 9<512 := short ..
    generalize word x (gate n) 9=y at *
    have l : y<512 := by assumption
    rcases show y=4 ∨ y=132 ∨ y=260 ∨ y=388 by omega with rfl|rfl|rfl|rfl <;> decide
  have b := a.next (show Valid 18 false 9 _
    0x80000000000000008000000000000000000000000000000080000000000000008000000000000000000000000000000000000000000000008000
    by decide +kernel)
  have c := b.next (show Valid 57 false 9 _ (shield 2) by decide +kernel)
  simpa only [show back false=0 from rfl,Int.sub_zero] using c

private theorem wait (h : Ready x n) (l : 0<n) (s : Nat) (e : s<6) :
    ¬lit (run x s) := by
  have b : Base (run x s) (gate n-↑s) (18+38*↑s) := by
    intro i g
    rw [h.1.below _ _ (by omega)]
    congr 1
    omega
  exact b.quiet (by unfold gate;omega) (by unfold gate;omega)

theorem send (h : Ready x n) (l : 0<n) (g : x (gate n)=true) :
    first x (15+26*n) := by
  have a := (positive h g).signal (by unfold flightTime;omega)
  rw [show 15+26*n=6+(flightTime n-9) by unfold flightTime;omega]
  exact first.shift a (wait h l)

theorem quiet (h : Ready x n) (l : 0<n) (g : x (gate n)=false) : ¬rings x := by
  rintro ⟨s,a⟩
  by_cases e : s<2
  · exact wait h l s (by omega) a
  rw [show s=2+(s-2) by omega,run_add] at a
  exact (persist (negative h g) (s-2)).1.quiet (by unfold gate;omega) (by unfold gate;omega) a

theorem exact (h : Ready x n) (l : 0<n) : rings x ↔ x (gate n)=true := by
  refine ⟨fun r => ?_,fun g => (send h l g).rings⟩
  cases e : x (gate n)
  · exact False.elim (quiet h l e r)
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beacon.Relay
