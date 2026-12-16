import Rule30.TrackBeaconBlind
import Rule30.TrackBeaconTrain

/-! A late restart can reproduce another input's entire finite reader
transcript. The proof includes all live launches, their actual times,
the initial band check and the polarity of each of the five probes. -/
namespace Rule30.TrackBeacon
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Ruler (frame)
set_option Elab.async false

variable {q : Clock} {x y : Row} {k t n K i : Nat} {P Q w : Word}

def floor (q : Clock) (K : Nat) := q.tap (3*K+15)

theorem pin_ge (a : k≤K) (b : i≤4) : floor q K≤pin q k i :=
  Int.le_of_lt (q.decreasing (by omega : 3*(k+i)+1<3*K+15))

theorem wire_ge (a : k≤K) : floor q K≤wire q k :=
  Int.le_of_lt (q.decreasing (by omega : 3*k+14<3*K+15))

theorem compare (h : ∀j≥floor q K,x j=y j) (a : k≤K) :
    head q x k=head q y k := by
  have e : clear q x k=clear q y k := by
    apply Bool.eq_iff_iff.mpr
    rw [clear,clear,List.all_eq_true,List.all_eq_true]
    exact forall_congr' fun i => forall_congr' fun b => by
      rw [h _ (pin_ge a (by have := List.mem_range.mp b;omega))]
  rw [head,head,e,h _ (wire_ge a)]

theorem repeated (h : ∀j≥floor q K,x j=y j) (a : k≤K) (g : i≤4) :
    mark q x k i=mark q y k i := by
  apply Bool.eq_iff_iff.mpr
  rw [mark,mark,Bool.and_eq_true,Bool.and_eq_true,h _ (pin_ge a g),
    List.all_eq_true,List.all_eq_true]
  apply and_congr_left
  intro _
  exact forall_congr' fun j => forall_congr' fun b => by
    rw [h _ (pin_ge a (by have := List.mem_range.mp b;omega))]

theorem mimic (u : ∀j≥q.tap (width P (DoubleRelay.Bobbin.Weave.input w)),
       x j=board q P w j)
    (h : ∀j≥floor q K,x j=board q P w j) (v : Visit q (board q P w) k t Q n)
    (a : k≤K) : Visit q x k t Q n := by
  induction v with
  | @start Q z e =>
    have d := e
    rw [board,decoded] at d
    obtain ⟨_,rfl,rfl⟩ := d
    apply Visit.start
    rw [reads,q.band,Nat.mul_zero,Nat.zero_add] at e ⊢
    exact fun j b c => (u j (Int.le_of_lt b)).trans (e j b c)
  | @next k t Q n prev live ih =>
    have g := Ruler.same h t
    have f := compare g (by omega : k≤K)
    rw [elapsed,count,←f]
    apply Visit.next (ih (by omega))
    rw [g _ (pin_ge (by omega : k≤K) (by decide : 0≤4)),live]

theorem transcript (e : Echo x (board q P w)) (K T : Nat) :
    ∃D,T<D ∧
      (∀k t Q n,Visit q (board q P w) k t Q n → k≤K → Visit q (frame x D) k t Q n) ∧
      (∀t,∀j≥floor q K,frame (frame x D) t j=frame (board q P w) t j) := by
  let b := q.tap (width P (DoubleRelay.Bobbin.Weave.input w))
  obtain ⟨D,d,f⟩ := e (min b (floor q K)) T
  have g : ∀j≥min b (floor q K),frame x D j=board q P w j := by
    intro j hj
    have r := f 0 j hj
    rwa [Nat.add_zero,Ruler.origin] at r
  have h : ∀j≥floor q K,frame x D j=board q P w j :=
    fun j a => g j (Int.le_trans (Int.min_le_right ..) a)
  exact ⟨D,d,fun _ _ _ _ => mimic (fun j a => g j (Int.le_trans (Int.min_le_left ..) a)) h,
    Ruler.same h⟩

theorem replay (e : Echo x (board q P w)) (s : Train q (board q P w) K) (T : Nat) :
    ∃D,T<D ∧ ∀i,i≤4 → Report q (frame x D) i := by
  obtain ⟨D,d,f,g⟩ := transcript e K T
  refine ⟨D,d,?_⟩
  intro i hi
  obtain ⟨t,Q,n,v,z,_⟩ := s.2.2.2 i hi
  refine ⟨K-i,t,Q,n,f _ _ _ _ v (by omega),?_⟩
  rw [repeated (g t) (by omega) hi,z]

end Rule30.TrackBeacon
