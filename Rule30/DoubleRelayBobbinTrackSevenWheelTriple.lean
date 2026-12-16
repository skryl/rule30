import Rule30.DoubleRelayBobbinTrackSevenWheelRoute
import Rule30.DoubleRelayBobbinTrackSevenAlarm

/-! Embed the faster listener in the tested three-high automaton by
inserting one zero between consecutive reads. Multiplication of physical
time by eight preserves every residue modulo seven. -/
namespace Rule30.TrackChime.Seven.Wheel
open TagRelay TagRelay.Apex
open ForwardLoom.B75.Diagonal (data enable agrees)
open Trio (State)
open Beacon.Long (test count)
set_option Elab.async false
set_option maxHeartbeats 1500000

open DoubleRelay.Bobbin.Track.Latch

def triple : Program where
  next r := latch (decide (r.val=5))
  closed := by decide +kernel

def spread (u : Nat → Bool) (m : Nat) := if m%2=0 then u (m/2) else false

theorem transfer (u : Nat → Bool) : Routed (trace u) (Seven.trace (spread u)) (8*·) := by
  constructor
  · intro a b _ _ l
    dsimp;omega
  · intro a _
    dsimp;omega
  intro t
  constructor
  · rintro ⟨m,e,rfl⟩
    rw [spread] at e
    split at e
    · refine ⟨date (m/2),⟨_,e,rfl⟩,?_⟩
      unfold date Seven.date
      omega
    contradiction
  rintro ⟨_,⟨m,e,rfl⟩,rfl⟩
  refine ⟨2*m,?_,?_⟩
  · rw [spread,if_pos (by omega),show 2*m/2=m by omega,e]
  unfold date Seven.date
  omega

theorem compare (u : Nat → Bool) (n : Nat) :
    Seven.scan (spread u) (2*n)=scan triple u n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have a : active (2*n)=decide ((phase n).val=5) := by
      unfold active phase date Seven.date
      simp only
      rw [show 4194304*(2*n)%7=1048576*n%7 by omega]
    rw [Nat.mul_succ,Seven.scan,Seven.scan,ih,a,spread,if_pos (by omega),
      show 2*n/2=n by omega,spread,if_neg (by omega),scan]
    rfl

variable {p q : Nat → Prop} {f : Nat → Nat} {x : Row} {u : Nat → Bool}

theorem transport (g : Routed p q f) : Span.locked q ↔ Span.locked p := by
  have z {i j k : Nat} (a : p i) (b : p j) (c : p k) :
      (TrackTriplet.close q (f i) (f j) (f k) ∧
        f i%7=5 ∧ f j%7=5 ∧ f k%7=5) ↔
      (TrackTriplet.close p i j k ∧ i%7=5 ∧ j%7=5 ∧ k%7=5) := by
    rw [TrackTriplet.close,TrackTriplet.close,routedEdge g a b,routedEdge g b c,
      g.phase a,g.phase b,g.phase c]
  constructor
  · rintro ⟨i,j,k,h,v⟩
    obtain ⟨_,a,rfl⟩ := (g.exactly i).mp h.1.1
    obtain ⟨_,b,rfl⟩ := (g.exactly j).mp h.2.1
    obtain ⟨_,c,rfl⟩ := (g.exactly k).mp h.2.2.2.1
    exact ⟨_,_,_,(z a b c).mp ⟨h,v⟩⟩
  rintro ⟨i,j,k,h,v⟩
  exact ⟨_,_,_,(z h.1.1 h.2.1 h.2.2.2.1).mpr ⟨h,v⟩⟩

theorem recognized (u : Nat → Bool) :
    (∃n,scan triple u n=3) ↔ Span.locked (trace u) := by
  rw [←transport (transfer u),←Seven.recognized]
  constructor
  · rintro ⟨n,e⟩
    exact ⟨2*n,(compare u n).trans e⟩
  rintro ⟨m,e⟩
  refine ⟨m,?_⟩
  rw [←compare]
  obtain ⟨k,h⟩ := Nat.exists_eq_add_of_le (show m≤2*m by omega)
  rw [h]
  clear h
  induction k with
  | zero => exact e
  | succ k ih =>
    rw [←Nat.add_assoc,Seven.scan,ih]
    exact (by decide +kernel : ∀p b,latch p 3 b=3) _ _

theorem actual (g : Armed triple x) (dense : Bool) :
    (∃t,test count dense x t) ↔ Span.locked (trace (data x)) :=
  (detected g (fun _ _ => rfl) _).trans (recognized _)

theorem three (g : Armed triple x) (l : Link p f) (e : Supplies x (sent p f)) (dense : Bool) :
    ((∃t,test count dense x t) ↔ Span.locked p) ∧
    ((∃j,∀m,j≤m → test count dense x (1048576*m+15679)) ↔ Span.locked p) := by
  obtain ⟨u,a,h⟩ := receive l.grid e
  rw [detected g a,repeats g a,recognized,h,transport l.route]
  exact ⟨Iff.rfl,Iff.rfl⟩

end Rule30.TrackChime.Seven.Wheel
