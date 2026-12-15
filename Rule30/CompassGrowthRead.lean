import Rule30.CompassGrowthSeed

/-!
One window of the current moving row suffices. Its rightmost 1
gives the original total, then the calibrated phase taps identify
the command. No clock, tap label or initial split is passed in.
The precision must be sufficient for the current level.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth
open Ruler (frame)
open HeadContact (single Train)
open Odometer (Clock)

namespace Deck
variable (d : Deck)

def identify (w t : Nat) : Point :=
  let j := Odometer.first (fun k => decide (t<6*d.period k)) w
  let o := decide (t<4*d.period j)
  ⟨j,o,t-d.base j o⟩

theorem identified {p : Point} (h : d.Valid p) {w : Nat} (u : p.j≤w) :
    d.identify w (d.time p)=p := by
  obtain ⟨a,b,c⟩ := d.interval h
  have seen : Odometer.first (fun k => decide (d.time p<6*d.period k)) w=p.j := by
    apply Tally.found u (decide_eq_true b)
    intro k hk
    have v : d.period (k+1)≤d.period p.j :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    rw [d.double] at v
    exact decide_eq_false (by omega)
  have o : decide (d.time p<4*d.period p.j)=p.out := by
    rw [Bool.eq_iff_iff,decide_eq_true_iff];exact c
  simp only [identify,seen,o]
  rw [time,show d.base p.j p.out+p.age-d.base p.j p.out=p.age by omega]

end Deck

def precision (n j : Nat) := index n+j+3
def radius (w : Nat) := single.distance (w-1)

def locate (x : Row) (w : Nat) :=
  radius w-Odometer.first (fun i => x (↑(radius w)-↑i)) (radius w)

def read (x : Row) (w : Nat) : Nat × Point :=
  let v := Tally.crop (radius w) x
  let n := locate v w
  let t := single.count (PhaseReader.atSite v n) w
  (n,(layout n).identify w t)

theorem fits {n j w : Nat} (h : precision n j≤w) : n≤radius w := by
  have a := (enough n).2
  have b := single.increasing (show index n<w-1 by unfold precision at h;omega)
  unfold size at a
  unfold radius
  omega

theorem located (n : Nat) (p : Point) {w : Nat} (h : precision n p.j≤w) :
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

theorem measured (n : Nat) {p : Point} (h : (layout n).Valid p)
    {w : Nat} (u : precision n p.j≤w) :
    single.count (PhaseReader.atSite (Tally.crop (radius w) (mount n p)) n) w=
      (layout n).time p := by
  let t := (layout n).time p
  have lt : t<2^w := by
    have b := ((layout n).interval h).2.1
    have c : (layout n).period p.j=2^(index n+p.j) := Nat.one_mul _
    have d : 2^(index n+p.j+3)≤2^w := Nat.pow_le_pow_right (by decide) u
    rw [Nat.pow_add 2 (index n+p.j)] at d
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

theorem decoded (n : Nat) {p : Point} (h : (layout n).Valid p)
    {w : Nat} (u : precision n p.j≤w) :
    read (mount n p) w=(n,p) := by
  have j : p.j≤w := by unfold precision at u;omega
  simp only [read,located n p u,measured n h u,(layout n).identified h j]

end Rule30.Rotor.Front.Pair.Compass.Growth
