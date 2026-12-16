import Rule30.DoubleRelayBobbinTrackLatchDuoGap
import Rule30.DoubleRelayBobbinTrackLatchDuoTest
import Rule30.DoubleRelayBobbinTrackLatchEdge

/-! Eliminate the underlying command indices. All hypotheses of the
successful-event test concern the pulse set and its order in time. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable {P v : Word} {H : Prop} {lit : Bool} {d i j a b : Nat}

def mark (P v : Word) (lit : Bool) (d i : Nat) := arrival P v lit d (pos P v i)

theorem presented (h : Emitter P v H) (lit : Bool) (d a : Nat) :
    pulses P v lit d a ↔ ∃i,High (initial P v) i ∧ mark P v lit d i=a := by
  constructor
  · rintro ⟨m,e,rfl⟩
    obtain ⟨i,y,rfl⟩ := (receive h lit m).mp e
    exact ⟨i,y,rfl⟩
  rintro ⟨i,y,rfl⟩
  exact ⟨_,(receive h lit _).mpr ⟨i,y,rfl⟩,rfl⟩

theorem growing (h : Emitter P v H) (lit : Bool) (d : Nat) (r : i<j) :
    mark P v lit d i<mark P v lit d j := by
  have t (k : Nat) : arrival P v lit d k<arrival P v lit d (k+1) := by
    unfold arrival
    apply Nat.add_lt_add_left
    cases lit
    · exact TrackClock.increases _ _ _
    exact TrackOrigin.rises (live h) _
  have s (k l : Nat) (a : k<l) : arrival P v lit d k<arrival P v lit d l := by
    induction l with
    | zero => omega
    | succ l ih =>
      rcases Nat.lt_or_eq_of_le (show k≤l by omega) with b|rfl
      · exact Nat.lt_trans (ih b) (t _)
      exact t _
  exact s _ _ (grows _ _ r)

theorem tick_bound (h : Emitter P v H) (lit : Bool) (d i : Nat) :
    i≤mark P v lit d i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => exact Nat.lt_of_le_of_lt ih (growing h lit d (Nat.lt_succ_self i))

theorem reflects (h : Emitter P v H) (r : mark P v lit d i<mark P v lit d j) : i<j := by
  rcases Nat.lt_trichotomy i j with p|rfl|p
  · exact p
  · omega
  exact (Nat.not_lt_of_ge (Nat.le_of_lt (growing h lit d p)) r).elim

theorem heard (h : Emitter P v H) (lit : Bool) (d i j : Nat) :
    TrackChime.adjacent (pulses P v lit d) (mark P v lit d i) (mark P v lit d j) ↔
      Bell.Adj (initial P v) i j := by
  have unique (k : Nat) (y : pulses P v lit d (mark P v lit d k)) :
      High (initial P v) k := by
    obtain ⟨u,b,e⟩ := (presented h lit d _).mp y
    rcases Nat.lt_trichotomy k u with l|rfl|l
    · have := growing h lit d l;omega
    · exact b
    have := growing h lit d l;omega
  constructor
  · rintro ⟨a,l,b,f⟩
    exact ⟨unique i a,unique j b,reflects h l,fun k r s y =>
      f _ (growing h lit d r) (growing h lit d s) ((presented h lit d _).mpr ⟨k,y,rfl⟩)⟩
  rintro ⟨a,b,l,f⟩
  refine ⟨(presented h lit d _).mpr ⟨i,a,rfl⟩,growing h lit d l,
    (presented h lit d _).mpr ⟨j,b,rfl⟩,?_⟩
  intro k r s y
  obtain ⟨m,g,rfl⟩ := (presented h lit d k).mp y
  exact f m (reflects h r) (reflects h s) g

def pair (lit : Bool) (f : Nat → Prop) :=
  ∃a b,TrackChime.adjacent f a b ∧ b%7=(a+delta lit)%7

theorem sound (t : Tuned P) (h : Emitter P v H) (s : ¬H → Edge.Last P v)
    (r : pair lit (pulses P v lit d)) : H := by
  obtain ⟨a,b,g,e⟩ := r
  obtain ⟨i,_,rfl⟩ := (presented h lit d _).mp g.1
  obtain ⟨j,_,rfl⟩ := (presented h lit d _).mp g.2.2.1
  have z := (heard h lit d i j).mp g
  obtain ⟨u,f⟩ := unique t h z (lit:=lit) (d:=d) e
  exact Edge.required h s z u f

theorem shift_pair (z : a%7=(d+left lit)%7) :
    b%7=(a+delta lit)%7 ↔ b%7=(d+right lit)%7 := by
  cases lit <;> simp only [left,right,delta,Bool.false_eq_true,if_true,if_false] at * <;> omega

theorem simple {f : Nat → Prop} (r : hits lit d f) : pair lit f := by
  obtain ⟨a,b,g,x,y⟩ := r
  exact ⟨a,b,g,(shift_pair x).mpr y⟩

end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo
