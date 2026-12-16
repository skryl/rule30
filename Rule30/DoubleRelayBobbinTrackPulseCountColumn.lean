import Rule30.DoubleRelayBobbinTrackPulseCountDelivery

/-! A fixed site reads the packet boundary, two independent fields
and the result, without being given the command number or the stride. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap.Count
open Slot (Pair Stock detector)
set_option Elab.async false

def openAt (X : Nat → Row) (t : Nat) :=
  Plan.mark X t ∧ ∀s,s<t → t≤s+18 → ¬Plan.mark X s

private theorem link {q : Pair} {k : Nat} (h : pulse q k) (z : k≠0) :
    ∃j,pulse q j ∧ j<k ∧ k≤j+18 := by
  have l : q.1.toNat≤1 := by cases q.1 <;> decide
  have r : q.2.toNat≤1 := by cases q.2 <;> decide
  rcases h with p|⟨j,p,rfl⟩
  · have f : ∃j,port q j ∧ j+8<k ∧ k≤j+8+18 := by
      rcases p with rfl|rfl|rfl|rfl|rfl
      · contradiction
      · exact ⟨0,Or.inl rfl,by unfold left;omega,by unfold left;omega⟩
      · exact ⟨left q,Or.inr (Or.inl rfl),by unfold left;omega,by unfold left;omega⟩
      · exact ⟨44,Or.inr (Or.inr (Or.inl rfl)),by unfold right;omega,by unfold right;omega⟩
      exact ⟨right q,Or.inr (Or.inr (Or.inr (Or.inl rfl))),by unfold right;omega,
        by unfold right;omega⟩
    obtain ⟨j,p,l,r⟩ := f
    exact ⟨j+8,Or.inr ⟨_,p,rfl⟩,l,r⟩
  exact ⟨j,Or.inl p,by omega,by omega⟩

variable {w : Stock} {x : Row} {n : Nat} {q : Pair}
variable (g : (plan w).Installed x) (f : Edits)
include g

theorem opened (t : Nat) :
    openAt (trace w x f) t ↔ ∃n q,w n=some q ∧ t=start n := by
  constructor
  · rintro ⟨m,l⟩
    obtain ⟨i,p,k,e,h,_,rfl⟩ := (marks g f t).mp m
    refine ⟨i,p,e,?_⟩
    by_cases z : k=0
    · rw [z,Nat.add_zero]
    obtain ⟨j,y,r,b⟩ := link h z
    have y' : high p (f i) j=true := by simp [high,show j≠95 by have := smallPulse h;omega]
    exact False.elim (l (start i+j) (by omega) (by omega)
      ((marks g f _).mpr ⟨i,p,j,e,y,y',rfl⟩))
  rintro ⟨n,q,e,rfl⟩
  refine ⟨(marks g f _).mpr ⟨n,q,0,e,Or.inl (Or.inl rfl),rfl,rfl⟩,?_⟩
  intro s l h m
  obtain ⟨i,p,k,_,a,_,rfl⟩ := (marks g f _).mp m
  have := smallPulse a
  unfold start at l h
  omega

theorem check (a : w n=some q) (u : Nat) (l : u≤95) :
    Plan.mark (trace w x f) (start n+u) ↔ pulse q u ∧ high q (f n) u=true := by
  rw [marks g f]
  constructor
  · rintro ⟨i,p,k,e,h,v,s⟩
    have := smallPulse h
    have d : n=i ∧ u=k := by unfold start at s;omega
    rw [d.1] at a
    have := Option.some.inj (a.symm.trans e)
    rw [d.1,d.2,this]
    exact ⟨h,v⟩
  rintro ⟨p,v⟩
  exact ⟨_,_,_,a,p,v,rfl⟩

theorem decode (a : w n=some q) :
    let X := trace w x f
    (Plan.mark X (start n+26) ↔ q.1=true) ∧
    (Plan.mark X (start n+65) ↔ q.2=true) ∧
    (¬Plan.mark X (start n+95) ↔ verdict (f n) q=true) := by
  dsimp only
  rw [check g f a _ (by decide),check g f a _ (by decide),check g f a _ (by decide)]
  refine ⟨?_,?_,?_⟩
  · rcases q with ⟨b,c⟩
    cases b <;> cases c <;> simp [pulse,port,left,right,high] <;> omega
  · rcases q with ⟨b,c⟩
    cases b <;> cases c <;> simp [pulse,port,left,right,high] <;> omega
  simp [lastLow,high]

theorem result (a : w n=some q) :
    detector.fires (trace w x f (start n+95)) ↔ verdict (f n) q=true := by
  rw [fired g f]
  constructor
  · rintro ⟨i,p,e,z,h⟩
    have b : n=i := by unfold start at z; omega
    subst i
    rw [Option.some.inj (a.symm.trans e)]
    exact h
  exact fun h => ⟨n,q,a,rfl,h⟩

end Rule30.DoubleRelay.Bobbin.Track.PulseGap.Count
