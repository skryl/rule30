import Rule30.CompassGrowthCounterStopEdit

/-!
Shift the moving counter by one period of the auxiliary ray.
The parity rail changes polarity. The final Y-zero marker writes
the bit that the stationary contact will actually receive.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Stop.Wave
open Ruler (frame same add)
open HeadContact (Train)
open Pulse (Path travel)

variable (q : Track) (y : Nat)

def later (p : Visit) := row q (y+1) p
def last := Visit.move 0 false (q.finish 0)
def tip := q.d.tip (q.finish 0)
def lag := q.d.finish 1-q.finish 0+1
def result := frame (later q y (last q)) (lag q)

theorem plus (p : Visit) :
    time q (y+1) p=q.d.period 1+time q y p := by
  have a (j : Nat) (o : Bool) : launch (y+1) j o=launch y j o+2 := by
    unfold launch;omega
  have b : q.d.period 1=2*q.period 0 := q.d.double 0
  cases p <;> rw [time,time,a,Nat.mul_add,b] <;> omega

theorem shifted (p : Visit) :
    Rightmost (later q y p) (row q y p) (q.aux 0) := by
  let e := q.d.tape.e
  let i := q.d.tape.i+1
  have a : frame e.seed (q.d.period 1)=e.phase (2^i*1) := by
    rw [Deck.period,Train.spacing,Nat.mul_one];rfl
  rw [later,row,plus,add,a,row]
  apply Ruler.front
  change Rightmost (e.phase (2^i*1)) e.seed (e.ray i)
  refine ⟨?_,e.armed i 1⟩
  have b : e.phase (2^i*0) (e.ray i)=false := e.value i 0
  rw [Nat.mul_zero,e.zero] at b
  rw [e.value,b];decide

/-- Invert the auxiliary reading in software to keep the same
two-counter program and label convention. No row is edited. -/
def sense (z : Row) := replace z (q.aux 0) (!z (q.aux 0))

theorem sensed {p : Visit} {z : Row} (g : ∀ i≥q.aux 0, z i=later q y p i) :
    ∀ i≥q.aux 0, sense q z i=row q y p i := by
  intro i hi
  have a := shifted q y p
  rw [sense,replace]
  split
  · rename_i h
    rw [h,g _ (Int.le_refl _)]
    exact (show ∀ b c : Bool, b≠c → (!b)=c by decide) _ _ a.1
  exact (g _ hi).trans (a.2 i (by omega))

theorem launch (x : Nat) (h : q.n=x+y) :
    frame (later q y (beginAt q x)) (2*y)=later q y (last q) := by
  have a := q.size 0
  rw [later,row,←add,later,row]
  apply congrArg (frame q.d.tape.e.seed)
  rw [beginAt,last,time,time];omega

theorem passing {s : Nat} (h : Valid q (y+1) (.move 0 false s)) :
    Live q (later q y (.move 0 false s)) false s ∧
    Path (later q y (.move 0 false s)) (q.aux 0) (q.d.tip s) true ∧
    later q y (.move 0 false s) (q.aux 0)=odd y := by
  have low := selector q (y+1) h
  rw [odd_succ,Bool.not_not] at low
  refine ⟨gate q (y+1) h,?_,low⟩
  let z := later q y (.move 0 false s)
  let t := q.d.tape.deeper 1
  let a := q.d.finish 1-s
  let b := y+1
  have lo : 0<s := Nat.lt_of_lt_of_le (q.bounds 0).1 h.1
  have hi : s≤q.d.finish 1 := Nat.le_trans h.2.1 (Nat.succ_le_succ (q.d.longer 0))
  have valid : a≤t.cap := by
    change q.d.finish 1-s≤q.d.cap 1
    unfold Deck.finish
    omega
  have e : q.period 0*Stop.launch (y+1) 0 false=q.d.period 1*(b+1) := by
    rw [show q.d.period 1=2*q.period 0 from q.d.double 0]
    simp [Stop.launch,b,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  have r : t.r=q.aux 0 := rfl
  have g : ∀ i≥q.aux 0, z i=t.row a b i := by
    rw [show z=later q y (.move 0 false s) from rfl,later,row,time,e]
    exact q.d.agrees 1 b lo hi
  have pulse : t.pulse a=q.d.tip s := by
    change q.d.tape.e.site-2*↑(q.d.finish 1)+2*↑a=q.d.tape.e.site-2*↑s
    unfold a
    omega
  have w := t.marker valid b
  rw [r,pulse] at w
  have u := w.order
  exact ⟨u,(g _ (by omega)).trans w.first,(g _ (by omega)).trans w.second,
    fun i l v => (g i (by omega)).trans (w.gap i l v)⟩

theorem marker :
    Live q (later q y (last q)) false (q.finish 0) ∧
    Path (later q y (last q)) (q.aux 0) (tip q) true ∧
    later q y (last q) (q.aux 0)=odd y :=
  passing q y ⟨(q.bounds 0).2.1,Nat.le_refl _,fun _ => ⟨rfl,rfl⟩⟩

theorem position :
    q.aux 0+2*(lag q:Int)=tip q ∨ q.aux 0+2*(lag q:Int)=tip q+1 := by
  have h : q.d.tip (q.d.finish 1)=q.aux 0+1 ∨ q.d.tip (q.d.finish 1)=q.aux 0+2 :=
    (q.d.tape.deeper 1).positions
  have a : q.finish 0≤q.d.finish 1 := Nat.succ_le_succ (q.d.longer 0)
  unfold tip lag Deck.tip at *
  omega

theorem delivered :
    travel (q.aux 0) (tip q)=lag q ∧ result q y (q.aux 0)=(!odd y) := by
  have a := position q
  have b := (marker q y).2.1
  have e : travel (q.aux 0) (tip q)=lag q := by unfold travel;omega
  have c := b.send
  rw [e,(marker q y).2.2,Bool.xor_true] at c
  exact ⟨e,c⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Stop.Wave
