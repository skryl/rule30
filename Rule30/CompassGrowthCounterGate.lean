import Rule30.CompassGrowthCounterClock

/-!
The active direction, zero decision and distinction between
ordinary transfer and extra increment are all literal ray bits.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Track
open Ruler (frame same)
open Pulse (Path)
open Tally (Board)

variable (q : Track)

def aux (j : Nat) := q.d.tap (4*j+1)

structure Contact (p : Slot) (i : Nat) (b : Bool) : Prop where
  marker : Path (q.row p) (q.d.tap i) (q.d.tip (q.age p)) true
  bit : q.row p (q.d.tap i)=b
  flag : q.row p (q.d.tap i+2)=decide (q.age p=q.d.finish i)
  write : frame (q.row p) 1 (q.d.tap i)=(q.row p (q.d.tap i) ^^ q.row p (q.d.tap i+2))

theorem contact {p : Slot} (h : q.Valid p) (i b : Nat) (hi : q.age p≤q.d.finish i)
    (e : q.base p=q.d.period i*(b+1)) :
    q.Contact p i (Tally.parity b) := by
  let t := q.d.tape.deeper i
  let a := q.d.finish i-q.age p
  have lo : 0<q.age p := Nat.lt_of_lt_of_le (q.bounds _).1 (q.limits h).1
  have valid : a≤t.cap := by
    change q.d.finish i-q.age p≤q.d.cap i
    unfold Deck.finish
    omega
  have r : t.r=q.d.tap i := rfl
  have g : ∀ j≥q.d.tap i, q.row p j=t.row a b j := by
    rw [row,time,e];exact q.d.agrees i b lo hi
  have pulse : t.pulse a=q.d.tip (q.age p) := by
    change q.d.tape.e.site-2*↑(q.d.finish i)+2*↑a=q.d.tape.e.site-2*↑(q.age p)
    unfold a
    omega
  have w := t.marker valid b
  rw [r,pulse] at w
  have u := w.order
  refine ⟨⟨u,(g _ (by omega)).trans w.first,(g _ (by omega)).trans w.second,
    fun j l v => (g j (by omega)).trans (w.gap j l v)⟩,?_,?_,?_⟩
  · exact (g _ (Int.le_refl _)).trans (t.literal valid b)
  · rw [g _ (by omega),←r,(t.wires valid b).1,Tally.flag]
    exact decide_eq_decide.mpr (by unfold a;omega)
  rw [same g 1 _ (Int.le_refl _),g _ (Int.le_refl _),g _ (by omega),←r,t.write valid]

theorem gate {p : Slot} (h : q.Valid p) : q.Contact p (4*p.index) p.out := by
  have a := q.contact h (4*p.index) (p.phase-1) (q.limits h).2 (by
    have g : 0<p.phase := by
      cases p with
      | move j o s => cases o <;> simp [Slot.phase]
      | grow _ | boot _ => simp [Slot.phase]
    rw [Nat.sub_add_cancel g,Nat.mul_comm]
    rfl)
  have b : Tally.parity (p.phase-1)=p.out := by
    cases p with
    | move j o s => cases o <;> simp [Slot.phase,Slot.out,Tally.parity]
    | grow _ | boot _ => rfl
  rwa [b] at a

/-- At the same receiving tap, a return launch numbered 32 has
an auxiliary 0 while the extra increment at launch 2 has a 1. -/
theorem auxiliary {p : Slot} (h : q.Valid p) (u : p.out=false) :
    q.row p (q.aux p.index)=p.extra := by
  have hi : q.age p≤q.d.finish (4*p.index+1) :=
    Nat.le_trans (q.limits h).2 (Nat.succ_le_succ (q.d.longer _))
  cases p with
  | move j o s =>
    change o=false at u
    subst o
    exact (q.contact h _ 15 hi (by
      simp [base,Slot.phase,Slot.index,period,q.d.double];omega)).bit
  | grow _ | boot _ =>
    exact (q.contact h _ 0 hi (by
      simp [base,Slot.phase,Slot.index,period,q.d.double])).bit

theorem extra {p : Slot} (h : q.Valid p) :
    (!q.row p (q.ray p.index) && q.row p (q.aux p.index))=p.extra := by
  have a : q.row p (q.ray p.index)=p.out := (q.gate h).bit
  cases b : p.out
  · rw [q.auxiliary h b,a,b];rfl
  rw [a,b]
  cases p with
  | move j o s => rfl
  | grow _ | boot _ => cases b

def test (p : Slot) := (q.report p).pc=.testX ∨ (q.report p).pc=.testY

/-- The tested natural is zero exactly when the physical flag
is set. Successful decrements and zero branches have opposite
Rule 30 writes on the same ray. -/
theorem zero {p : Slot} (h : q.Valid p) (t : q.test p) :
    let c := q.report p
    let z := q.row p
    let r := q.ray p.index
    let b := decide ((if c.pc=.testX then c.x else c.y)=0)
    z (r+2)=b ∧ frame z 1 r=(z r ^^ b) := by
  have a : q.row p (q.ray p.index+2)=decide (q.age p=q.finish p.index) := (q.gate h).flag
  have b : decide (q.age p=q.finish p.index)=
      decide ((if (q.report p).pc=.testX then (q.report p).x else (q.report p).y)=0) := by
    cases p with
    | grow _ | boot _ => simp [test,report] at t
    | move j o s =>
      have f := q.size j
      simp only [Valid] at h
      by_cases mid : (s-q.start j)%2=1
      · cases o <;> simp [test,report,mid] at t
      cases o <;> simp [report,mid,Slot.index,age,decide_eq_decide] <;> omega
  exact ⟨a.trans b,(q.gate h).write.trans (congrArg (fun v => q.row p (q.ray p.index) ^^ v)
    (a.trans b))⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Track
