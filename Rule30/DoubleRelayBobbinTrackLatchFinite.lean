import Rule30.DoubleRelayBobbinTrackLatchTicks

/-! Every pair of infinite increasing date streams has a common
thinning invisible to any given finite unary-time listener, if that
listener starts at the first retained pulse. The same source indices
are deleted on both sides. Even a report on a quiet tick counts. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Silence
open FiniteDriver
set_option Elab.async false

variable (m : Machine) {f g : Nat → Nat}

def Same (f g : Nat → Nat) :=
  (∀i,state m f i=state m g i) ∧
  (∀i,alarms m f i ↔ alarms m g i) ∧
  (fires m f ↔ fires m g)

def Long (f : Nat → Nat) (i : Nat) :=
  size m < f (i+1)-f i ∧ common (size m) ∣ f (i+1)-f i

theorem equivalent (p : Strict f) (q : Strict g) (x : f 0=0) (y : g 0=0)
    (a : ∀i,Long m f i) (b : ∀i,Long m g i) : Same m f g := by
  have d (i : Nat) (c : state m f i=state m g i) :
      packet m (state m f i) (f (i+1)-f i)=packet m (state m g i) (g (i+1)-g i) := by
    rw [c]
    exact equal m _ _ _ (a i).1 (b i).1 (a i).2 (b i).2
  have u (i : Nat) : state m f i=state m g i := by
    induction i with
    | zero => rw [state,state,x,y];rfl
    | succ i ih => rw [←(next m p i).1,←(next m q i).1,d i ih]
  have v (i : Nat) : alarms m f i ↔ alarms m g i := by
    rw [←(next m p i).2,←(next m q i).2,d i (u i)]
  exact ⟨u,v,by rw [occurs m p x,occurs m q y];exact exists_congr v⟩

theorem indistinguishable (p : Strict f) (q : Strict g) (n : Nat) (skip : Nat → Nat) :
    ∃r : Nat → Nat,n≤r 0 ∧ Strict r ∧ (∀i,r i+skip i<r (i+1)) ∧
      Same m (reset f r) (reset g r) := by
  obtain ⟨r,w,z⟩ := thin f g (positive (size m)) n (fun i => size m+skip i)
  have s : Strict r := by intro i;have := (z i).1;omega
  refine ⟨r,w,s,fun i => by have := (z i).1;omega,?_⟩
  have long (t : Nat → Nat) (a : Strict t) (i : Nat)
      (d : common (size m) ∣ t (r (i+1))-t (r i)) : Long m (reset t r) i := by
    rw [Long,reset_more a s]
    have h := (z i).1
    have c := grow a _ _ (Nat.le_of_lt (s i))
    exact ⟨by omega,d⟩
  exact equivalent m (reset_strict p s) (reset_strict q s)
    (Nat.sub_self _) (Nat.sub_self _)
    (fun i => long f p i (z i).2.1) (fun i => long g q i (z i).2.2)

theorem constant_answer (p : Strict f) (q : Strict g) (n : Nat) (skip : Nat → Nat)
    {A B : Prop}
    (x : ∀r,n≤r 0 → Strict r → (∀i,r i+skip i<r (i+1)) → (fires m (reset f r) ↔ A))
    (y : ∀r,n≤r 0 → Strict r → (∀i,r i+skip i<r (i+1)) → (fires m (reset g r) ↔ B)) :
    A ↔ B := by
  obtain ⟨r,a,b,c,d⟩ := indistinguishable m p q n skip
  exact (x r a b c).symm.trans (d.2.2.trans (y r a b c))

end Rule30.DoubleRelay.Bobbin.Track.Latch.Silence
