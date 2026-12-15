import Rule30.CompassGrowthCounterSeed

/-!
A snapshot reader for every valid instruction. Locate the original
mass at the right edge, then use the existing single-pulse phase
taps to recover the current level. No left endpoint is needed.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter
open HeadContact (single)
open Odometer (Clock)
open Ruler (frame)

namespace Track
variable (q : Track)

def identify (w t : Nat) : Slot :=
  let j := Odometer.first (fun i => decide (t<48*q.period i)) w
  let p := q.period j
  if t<31*p then .boot (t-2*p)
  else if t<32*p then .move j true (t-31*p)
  else if t-32*p≤q.finish j then .move j false (t-32*p)
  else .grow j

theorem identified {p : Slot} (h : q.Valid p) {w : Nat} (u : p.j≤w) :
    q.identify w (q.time p)=p := by
  obtain ⟨a,_,b⟩ := q.interval h
  have seen : Odometer.first (fun i => decide (q.time p<48*q.period i)) w=p.j := by
    apply Tally.found u (decide_eq_true b)
    intro i hi
    have f : q.period (i+1)≤q.period p.j :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    rw [q.stride] at f
    exact decide_eq_false (by omega)
  simp only [identify,seen]
  have e := q.bounds p.index
  have v := q.limits h
  cases p with
  | move j o s =>
    cases o <;> simp [time,base,age,Slot.index,Slot.j,Slot.phase] at e v ⊢ <;>
      (repeat' split) <;> simp <;> omega
  | boot s =>
    simp [time,base,age,Slot.index,Slot.j,Slot.phase] at e v ⊢
    rw [if_pos (by omega)]
    simp [Nat.add_sub_cancel_left]
  | grow j =>
    have g := q.slack j
    simp [time,base,age,Slot.index,Slot.j,Slot.phase,q.stride] at e v ⊢
    split
    · omega
    split
    · omega
    split
    · omega
    rfl

end Track

def precision (n j : Nat) := index (2*n)+4*j+6

def decode (z : Row) (w : Nat) : Nat × Slot :=
  let v := Tally.crop (radius w) z
  let n := locate v w
  let t := single.count (PhaseReader.atSite v n) w
  (n,(layout n).identify w t)

def read (z : Row) (w : Nat) :=
  let s := decode z w
  (layout s.1).report s.2

theorem fits {n j w : Nat} (h : precision n j≤w) : n≤radius w := by
  have a : Growth.precision (2*n) (4*j)≤w := by
    unfold precision at h
    unfold Growth.precision
    omega
  have b := Growth.fits a
  omega

theorem located (n : Nat) (p : Slot) {w : Nat} (h : precision n p.j≤w) :
    locate (Tally.crop (radius w) (mount n p)) w=n := by
  let r := radius w
  have u : n≤r := fits h
  obtain ⟨_,m,b⟩ := extent n p
  have e : Odometer.first (fun i => Tally.crop r (mount n p) (↑r-↑i)) r=r-n := by
    apply Tally.found (by omega)
    · rw [show (↑r-↑(r-n:Nat):Int)=n by omega,Tally.crop,if_pos (by omega)]
      exact m
    intro i hi
    rw [Tally.crop,if_pos (by omega)]
    exact b _ (.inr (by omega))
  change r-Odometer.first _ r=n
  rw [e]
  omega

theorem measured (n : Nat) {p : Slot} (h : (layout n).Valid p)
    {w : Nat} (u : precision n p.j≤w) :
    single.count (PhaseReader.atSite (Tally.crop (radius w) (mount n p)) n) w=
      (layout n).time p := by
  let t := (layout n).time p
  have lt : t<2^w := by
    have b := ((layout n).interval h).2.2
    have c : (layout n).period p.j=2^(index (2*n)+4*p.j) := Nat.one_mul _
    have d : 2^(index (2*n)+4*p.j+6)≤2^w := Nat.pow_le_pow_right (by decide) u
    rw [Nat.pow_add 2 (index (2*n)+4*p.j)] at d
    rw [c] at b
    unfold t
    omega
  apply single.clock.exact_phase (delay:=id) (fun _ _ _ _ => rfl) _ _ _ lt
  intro i hi
  have b : single.distance i≤radius w := by
    by_cases eq : i=w-1
    · rw [eq];exact Nat.le_refl _
    exact Nat.le_of_lt (single.increasing (by omega))
  have k : single.clock.tap i+1≤radius w := b
  have l := fits u
  have e : single.phase t=(layout n).row p := by
    change frame single.seed (1*t)=frame single.seed t
    rw [Nat.one_mul]
  change PhaseReader.atSite (Tally.crop (radius w) (mount n p)) n
    (0-1-↑(single.clock.tap i))=_
  rw [PhaseReader.atSite,Tally.crop,if_pos (by omega),mount,PhaseReader.atSite,
    show -(n:Int)+(↑n+(0-1-↑(single.clock.tap i)))=0-1-↑(single.clock.tap i) by omega,
    Clock.sample,single.state]
  rw [←e]
  rfl

theorem decoded (n : Nat) {p : Slot} (h : (layout n).Valid p)
    {w : Nat} (u : precision n p.j≤w) :
    decode (mount n p) w=(n,p) ∧ read (mount n p) w=(layout n).report p := by
  have j : p.j≤w := by unfold precision at u;omega
  simp only [read,decode,located n p u,measured n h u,(layout n).identified h j,and_self]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter
