import Rule30.TagRelayApexBeaconStream
import Rule30.TagRelayApexSelvedgeStock

/-! A final turn displaced one site east still has an exact phase-five test. The entire terminal launch, its seam and the infinite stock background contain no seven-tick signature. -/
namespace Rule30.TagRelay.Apex.Beacon
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready span code)
open Fixed (tone baseline)
open Fir (view)
set_option Elab.async false

open Selvedge (offset)
open Rotor.Front.Pair.Compass (bit)

private theorem same {t r : Nat} (e : ∀j : Nat,j≤6 → Selvedge.quiet (t+j)=Selvedge.quiet (r+j)) :
    Fixed.signature Selvedge.quiet t=Fixed.signature Selvedge.quiet r := by
  unfold Fixed.signature
  have a : Selvedge.quiet t=Selvedge.quiet r := e 0 (by decide)
  rw [a,e 1 (by decide),e 2 (by decide),e 3 (by decide),
      e 4 (by decide),e 5 (by decide),e 6 (by decide)]

set_option maxRecDepth 9000
set_option maxHeartbeats 30000000

theorem absent (t : Nat) : Fixed.signature Selvedge.quiet t=false := by
  have a : ∀k : Fin 763,Fixed.signature Selvedge.quiet k.val=false := by decide +kernel
  by_cases h : t<763
  · exact a ⟨t,h⟩
  let r := 662+(t-662)%101
  refine (same (r:=r) ?_).trans (a ⟨r,by unfold r;omega⟩)
  intro j _
  unfold r
  rw [Selvedge.quiet,Selvedge.quiet,if_neg (by omega),if_neg (by omega)]
  exact bit.same (by omega)

variable {x : Row} {i : Nibble} {k : Nat} {wide : Bool}

theorem ending (g : Ready x (Selvedge.finish k) i) (h : k≤spins wide) :
    Frame wide x (offset k) i := by
  apply standard (r:=reader) (n:=1292+7*k) (y:=supply (carry k Fixed.lower)) g
    (by omega) (by unfold offset;omega)
  cases wide <;> simp [spins,distanceMax,offset] at * <;> omega

theorem delimiter (g : Ready x (Selvedge.finish k) i) : Blank (run x (offset k)) := by
  intro j l u
  have z : ∀k : Fin 423,22≤k.val → Selvedge.startup.testBit k.val=false := by decide +kernel
  rw [←run_add,Selvedge.last g,Selvedge.quiet,if_pos (by omega)]
  exact z ⟨j,by omega⟩ l

theorem last (g : Ready x (Selvedge.finish k) i) (h : k≤spins wide)
    (dense : Bool) (t : Nat) : found wide dense x t ↔ i=5 ∧ t=2109 := by
  by_cases r : t<offset k
  · exact (ending g h).exact (delimiter g) _ r
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt r)
  refine iff_of_false ?_ (by unfold offset;omega)
  intro u
  have z := front u Selvedge.quiet s (by intro j _;rw [Nat.add_assoc,Selvedge.last g])
  rw [absent] at z
  contradiction

end Rule30.TagRelay.Apex.Beacon
