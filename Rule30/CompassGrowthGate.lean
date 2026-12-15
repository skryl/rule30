import Rule30.CompassGrowthStep

/-!
A raw tap holds the direction. A raw bit two rays above it shows
whether its countdown is zero and selects the write on that tap.
The return simultaneously runs two countdowns, one including all
the units of new growth.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth
open HeadContact (Train)
open Ruler (frame add same)
open Pulse (Path)
open Tally (Board)

namespace Deck
variable (d : Deck)

def tip (age : Nat) := d.tape.e.site-2*↑age

structure Gate (p : Point) (j : Nat) (b : Bool) : Prop where
  path : Path (d.row p) (d.tap j) (d.tip p.age) true
  bit : d.row p (d.tap j)=b
  zero : d.row p (d.tap j+2)=decide (p.age=d.finish j)
  write : frame (d.row p) 1 (d.tap j)=(d.row p (d.tap j) ^^ d.row p (d.tap j+2))
  side : p.age<d.finish j → d.row p (d.tap j+1)=false

/-- On and above the tap, the linear clock has the same effect as
the Tally clock, whose extra factor is odd. -/
theorem agrees (j b : Nat) {age : Nat} (lo : 0<age) (hi : age≤d.finish j) :
    let q := d.tape.deeper j
    ∀ i≥q.r, frame d.tape.e.seed (d.period j*(b+1)+age) i=
      q.row (d.finish j-age) b i := by
  let q := d.tape.deeper j
  have f : d.finish j=q.L := rfl
  have age_eq : q.age (d.finish j-age)=age := by rw [Board.age,←f];omega
  change ∀ i≥q.r, frame q.e.seed (q.e.spacing q.i*(b+1)+age) i=_
  rw [add,Train.spacing,Nat.mul_assoc]
  change ∀ i≥q.r, frame (q.e.phase (2^q.i*(b+1))) age i=q.row (d.finish j-age) b i
  simp only [Board.row,age_eq,Board.epoch]
  apply same
  intro k h
  by_cases u : k=q.r
  · rw [u,Board.r,q.e.value,q.e.value,Tally.rank,Tally.stamp,Tally.odd_mul]
  have v : q.e.ray q.i<k := by change q.r<k;omega
  exact (q.e.armed _ _ _ v).trans (q.e.armed _ _ _ v).symm

theorem gate (p : Point) (j b : Nat) (lo : 0<p.age) (hi : p.age≤d.finish j)
    (clock : d.base p.j p.out=d.period j*(b+1)) : d.Gate p j (Tally.parity b) := by
  let q := d.tape.deeper j
  let a := d.finish j-p.age
  have valid : a≤q.cap := by change d.finish j-p.age≤d.cap j;unfold finish;omega
  have r : q.r=d.tap j := rfl
  have g : ∀ i≥d.tap j, d.row p i=q.row a b i := by
    rw [row,time,clock];exact d.agrees _ _ lo hi
  have pulse : q.pulse a=d.tip p.age := by
    change q.e.site-2*↑(d.finish j)+2*↑a=q.e.site-2*↑p.age
    unfold a
    omega
  have w := q.marker valid b
  rw [r,pulse] at w
  have h := w.order
  refine ⟨⟨h,(g _ (by omega)).trans w.first,(g _ (by omega)).trans w.second,
    fun i l u => (g i (by omega)).trans (w.gap i l u)⟩,?_,?_,?_,?_⟩
  · exact (g _ (Int.le_refl _)).trans (q.literal valid b)
  · rw [g _ (by omega),←r,(q.wires valid b).1,Tally.flag]
    exact decide_eq_decide.mpr (by unfold a;omega)
  · rw [same g 1 _ (Int.le_refl _),g _ (Int.le_refl _),g _ (by omega),←r,q.write valid]
  intro early
  have f : q.r+1<q.pulse a := by
    have v := q.positions
    unfold Board.pulse a
    omega
  rw [r,pulse] at f
  exact (g _ (by omega)).trans (w.gap _ (by omega) f)

/-- Test at j while transferring in either direction. -/
theorem sender {p : Point} (h : d.Valid p) (hi : p.age≤d.finish p.j) :
    d.Gate p p.j p.out := by
  have u : 0<p.age := Nat.lt_of_lt_of_le (d.bounds p.j).1 h.1
  cases e : p.out
  · exact d.gate p p.j 3 u hi (by simp [base,e,Nat.mul_comm])
  exact d.gate p p.j 2 u hi (by simp [base,e,Nat.mul_comm])

/-- The return also tests how much farther X must grow. This gate
uses the next level's physical site even before the old one empties. -/
theorem closing {p : Point} (h : d.Valid p) : d.Gate p p.control p.out := by
  by_cases o : p.out=true
  · rw [Point.control,if_pos o]
    exact d.sender h (by simpa [Point.control,o] using h.2)
  have u : 0<p.age := Nat.lt_of_lt_of_le (d.bounds p.j).1 h.1
  rw [Point.control,if_neg o,Bool.eq_false_iff.mpr o]
  exact d.gate p (p.j+1) 1 u (by simpa [Point.control,o] using h.2)
    (by simp [base,o,d.double];omega)

theorem side_write {p : Point} {j : Nat} {b : Bool} (g : d.Gate p j b)
    (u : p.age<d.finish j) :
    let r := d.tap j
    frame (d.row p) 1 (r-1)=(d.row p (r-1) ^^ b) := by
  dsimp only
  rw [Pulse.update,Ruler.origin,Int.sub_add_cancel,show d.tap j-1+2=d.tap j+1 by omega,
    g.side u,g.bit,Bool.or_false]

theorem zero {p : Point} (h : d.Valid p) (hi : p.age≤d.finish p.j) :
    d.row p (d.tap p.j+2)=decide ((if p.out then d.x p else d.y p)=0) := by
  rw [(d.sender h hi).zero]
  cases e : p.out <;> simp [x,y,e] <;> omega

theorem grow {p : Point} (h : d.Valid p) (o : p.out=false) :
    let r := d.tap (p.j+1)
    d.row p r=false ∧ d.row p (r+2)=decide (d.x p=d.total (p.j+1)) ∧
      frame (d.row p) 1 r=d.row p (r+2) := by
  have g := d.closing h
  rw [Point.control,o,if_neg (by decide)] at g
  have m := h.1
  dsimp only
  rw [g.bit,g.write,g.bit,g.zero,Bool.false_xor,d.fixed,x,o,if_neg (by decide)]
  exact ⟨rfl,decide_eq_decide.mpr (by omega),rfl⟩

end Deck
end Rule30.Rotor.Front.Pair.Compass.Growth
