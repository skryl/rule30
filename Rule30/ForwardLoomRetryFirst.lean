import Rule30.ForwardLoomRetryClock

/-! Arbitrarily many missed transmissions. Every open return after
exhaustion accepts. The result gives the exact first physical alarm
and excludes the entire preceding ordinary time interval. -/
namespace Rule30.ForwardLoom.Retry
open Bobbin
open HiddenTile.Holly.Home.Nine

def Fair (p : Gate) := ∀k,∃m,k≤m ∧ p m=true

def Next (p : Gate) (k m : Nat) :=
  k≤m ∧ p m=true ∧ ∀r,k≤r → r<m → p r=false

def First (x : Row) (t : Nat) :=
  found x t ∧ detector.fires (run x t) ∧
  ∀s,s<t → ¬found x s ∧ ¬detector.fires (run x s)

def Missed (x : Row) (k : Nat) :=
  packet (run x (stride*k)) ∧ run x (stride*k+952) sensor=true ∧
  ¬detector.fires (run x (stride*k+952))

variable {x : Row} {d n k m : Nat} {p : Gate}

theorem Loop.fair (a : Loop p n) (h : p m=true) : Fair p := by
  intro k
  have l := Nat.mul_le_mul_right k a.1
  refine ⟨m+n*k,by omega,?_⟩
  rwa [a.multiple]

theorem nextOfOpen {m : Nat} (q : k≤m) (h : p m=true) : ∃j,Next p k j := by
  by_cases a : ∃r,k≤r ∧ r<m ∧ p r=true
  · obtain ⟨r,l,b,v⟩ := a
    exact nextOfOpen l v
  refine ⟨m,q,h,fun r l b => ?_⟩
  cases u : p r
  · rfl
  exact False.elim (a ⟨r,l,b,u⟩)
termination_by m

theorem Fair.next (a : Fair p) (k : Nat) : ∃j,Next p k j := by
  obtain ⟨m,l,u⟩ := a k
  exact nextOfOpen l u

theorem Loaded.again (g : Loaded x d p .w) (l : halt d≤k) :
    packet (run x (stride*k)) ∧
    (detector.fires (run x (stride*k+952)) ↔ p k=true) := by
  refine ⟨by rw [g.sends,vacant,terminal];exact l,?_⟩
  rw [(g.trigger _).2]
  constructor
  · rintro ⟨r,e,b,_⟩
    rwa [show k=r by unfold stride at e;omega]
  exact fun u => ⟨k,rfl,u,l⟩

theorem Loaded.first (g : Loaded x d p .w) (a : Next p (halt d) m) :
    First x (stride*m+952) ∧ ∀k,halt d≤k → k<m → Missed x k := by
  constructor
  · refine ⟨(g.trigger _).1.mpr ⟨m,rfl,a.2.1,a.1⟩,(g.again a.1).2.mpr a.2.1,fun t l => ?_⟩
    rw [(g.trigger t).1,(g.trigger t).2,and_self]
    rintro ⟨r,e,b,h⟩
    have := a.2.2 r h (by unfold stride at e l;omega)
    rw [this] at b
    contradiction
  intro k l u
  have e := a.2.2 k l u
  exact ⟨(g.again l).1,by rw [(g.gate k).1,e];rfl,by rw [(g.again l).2,e];decide⟩

theorem Loaded.delivery (g : Loaded x d p .w) (a : Fair p) :
    ∃m,Next p (halt d) m ∧ First x (stride*m+952) ∧ ∀k,halt d≤k → k<m → Missed x k := by
  obtain ⟨j,e⟩ := a.next (halt d)
  exact ⟨j,e,g.first e⟩

theorem Loaded.infinitely (g : Loaded x d p .w) (a : Fair p) (t : Nat) :
    ∃s,t<s ∧ found x s ∧ detector.fires (run x s) := by
  obtain ⟨j,h,l⟩ := a (halt d+t)
  exact ⟨stride*j+952,by unfold stride;omega,(g.trigger _).1.mpr ⟨j,rfl,l,by omega⟩,
    (g.again (k:=j) (by omega)).2.mpr l⟩

end Rule30.ForwardLoom.Retry
