import Rule30.DoubleRelayBobbinTrackLatchDuoTwinGate
import Rule30.DoubleRelayBobbinTrackLatchDuoShutterAlarm

/-! The age-seven wave reaches site 2 after the same flight from
both contacts. In the absence of either signal the shield persists
forever, including against an arbitrary upper tail of the row. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.Twin
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (short)
open Center.Reverse renaming word → wrd
set_option Elab.async false
open Shutter (Verdict)

variable {x y : Row} {A : Int} {a b c d i : Bool} {t m : Nat}

/-- Dates relative to the initial row or the enabled/inhibited tick-two row. -/
def date (t : Nat) (A : Int) (f : Bool) := t+2*A.toNat+(if f then 14 else 36)
def remaining (t : Nat) (A : Int) (f : Bool) := t+2*A.toNat+(if f then 12 else 34)

namespace Loaded

theorem waiting (g : Loaded x A a b c d) (l : 153≤A) (q : (122-A)%13=12)
    (n : Nat) (k : n≤36) : Beam.waiting (trial x A i) n := by
  intro j h
  have p := ((g.level i).advance j).1
  exact p.quiet (by omega) (by omega)

theorem stopped (g : Loaded x A a b c d) (l : 153≤A) (q : (122-A)%13=12)
    (e : output a b c d i=false) : ¬rings (trial x A i) := by
  rintro ⟨n,h⟩
  rcases Nat.lt_or_ge n 16 with u|u
  · exact g.waiting l q 16 (by decide) n u h
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le u
  rw [run_add] at h
  exact ((g.lock e).keep (by decide) r).1.quiet (by omega) (by omega) h

theorem launched (g : Loaded x A a b c d) (l : 153≤A) (q : (122-A)%13=12)
    (e : output a b c d i=true) :
    first (trial x A i) (remaining 0 A (early a b i)+1) := by
  let n := ((A-6)/13).toNat
  have v : site n=A+3 := by unfold site n;omega
  cases h : early a b i
  · have f := g.slow h e
    rw [←v] at f
    have b := (f.signal (by unfold flightTime;omega)).shift (g.waiting l q 36 (by decide))
    rw [show remaining 0 A false+1=36+(flightTime n-7) by
      unfold remaining flightTime;rw [if_neg (by decide)];unfold site at v;omega]
    exact b
  have f := g.quick h
  rw [←v] at f
  have b := (f.signal (by unfold flightTime;omega)).shift (g.waiting l q 14 (by decide))
  rw [show remaining 0 A true+1=14+(flightTime n-7) by
    unfold remaining flightTime;rw [if_pos rfl];unfold site at v;omega]
  exact b

theorem judge (g : Loaded x A a b c d) (l : 153≤A) (q : (122-A)%13=12)
    (z : Armed y (site m)) (w : Beam.waiting y t) (r : run y t=trial x A i) :
    Verdict y (remaining t A (early a b i)) (output a b c d i) := by
  have s (e : output a b c d i=true) : first y (remaining t A (early a b i)+1) := by
    rw [show remaining t A (early a b i)+1=t+(remaining 0 A (early a b i)+1)
      by unfold remaining;omega]
    apply first.shift _ w
    rw [r]
    exact g.launched l q e
  have k : rings y ↔ output a b c d i=true := by
    refine ⟨?_,fun e => (s e).rings⟩
    rintro ⟨n,h⟩
    rcases Nat.lt_or_ge n t with e|e
    · exact False.elim (w n e h)
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le e
    rw [run_add,r] at h
    cases f : output a b c d i
    · exact False.elim (g.stopped l q f ⟨u,h⟩)
    rfl
  refine ⟨(Column.equivalence z).trans k,?_,?_,?_⟩
  · rw [Column.Heartbeat.exact_clock z,k]
    cases output a b c d i <;> decide
  · intro j
    rw [Column.Heartbeat.first_miss z]
    constructor
    · intro v
      have e := k.mp v.rings
      exact ⟨e,Nat.add_right_cancel (v.unique (s e))⟩
    rintro ⟨e,rfl⟩
    exact s e
  intro e
  rw [Column.time z,show remaining t A (early a b i)-1+2=remaining t A (early a b i)+1 by
    unfold remaining;omega]
  exact s e

end Loaded
end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.Twin
