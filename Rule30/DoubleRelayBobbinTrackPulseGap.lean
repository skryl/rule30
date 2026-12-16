import Rule30.DoubleRelayBobbinTrackPulseGapLogic

/-! An infinite autonomous row with eventually unbounded inter-visit
times. The primary appointments are fixed independently of the data.
In paired mode the selected completion times are not fixed by them. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap
open Plan
set_option Elab.async false

def stamp : Nat → Nat
  | 0 => 0
  | i+1 => stamp i + 18*(i+1)

theorem grows (i : Nat) : i≤stamp i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => rw [stamp]; omega

theorem spacing {i j : Nat} (h : i<j) : stamp i+18≤stamp j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [stamp]
    by_cases z : i=j
    · subst i; omega
    have := ih (by omega)
    omega

def asks (t : Nat) := (List.range (t+1)).any (fun i => stamp i == t)

theorem asks_iff (t : Nat) : asks t=true ↔ ∃i,t=stamp i := by
  rw [asks,List.any_eq_true]
  constructor
  · rintro ⟨i,_,e⟩
    exact ⟨i,(beq_iff_eq.mp e).symm⟩
  rintro ⟨i,rfl⟩
  exact ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le (grows i)),beq_iff_eq.mpr rfl⟩

def route (pairs : Bool) : Plan where
  ask := asks
  pair := pairs
  apart := by
    intro s t u v l
    obtain ⟨i,rfl⟩ := (asks_iff s).mp u
    obtain ⟨j,rfl⟩ := (asks_iff t).mp v
    by_cases z : j<i
    · have := spacing z
      omega
    have : i≠j := fun d => Nat.lt_irrefl _ (d ▸ l)
    exact spacing (by omega)

def date (pairs : Bool) (X : Nat → Row) (i : Nat) :=
  (route pairs).arrive X (stamp i)

variable {pairs : Bool} {X : Nat → Row} {x : Row}

theorem slot (pairs : Bool) (i : Nat) : (route pairs).ask (stamp i)=true :=
  (asks_iff _).mpr ⟨_,rfl⟩

theorem primary (f : (route pairs).Follows X) (g : (route pairs).Installed (X 0)) (t : Nat) :
    first X t ↔ ∃i,t=stamp i :=
  (f.opening g t).trans (asks_iff t)

theorem terminal (f : (route pairs).Follows X) (g : (route pairs).Installed (X 0)) (t : Nat) :
    last X t ↔ ∃i,t=date pairs X i := by
  rw [f.closing g]
  constructor
  · rintro ⟨s,q,e⟩
    obtain ⟨i,rfl⟩ := (asks_iff s).mp q
    exact ⟨i,e⟩
  rintro ⟨i,e⟩
  exact ⟨_,slot _ i,e⟩

theorem intervals (pairs : Bool) (X : Nat → Row) (i : Nat) :
    date pairs X i + 18*i+10 ≤ date pairs X (i+1) ∧
    date pairs X (i+1) ≤ date pairs X i + 18*i+26 := by
  have l := (route pairs).bounds X (stamp i)
  have r := (route pairs).bounds X (stamp (i+1))
  rw [stamp] at r
  unfold date
  rw [stamp]
  omega

theorem unbounded (pairs : Bool) (X : Nat → Row) (d : Nat) :
    ∀i,d≤i → date pairs X i+d<date pairs X (i+1) := by
  intro i l
  have := (intervals pairs X i).1
  omega

theorem alarm (g : (route pairs).Installed x) (i : Nat) :
    first (run x) (stamp i) ∧
    run x (stamp i+2) 3=data (run x (stamp i)) ∧
    run x (stamp i+3) 2=data (run x (stamp i)) ∧
    last (run x) (date pairs (run x) i) := by
  have h := ordinary (route pairs) x
  obtain ⟨_,u,v⟩ := gate g (slot _ i)
  exact ⟨(primary h g _).mpr ⟨_,rfl⟩,u,v,(terminal h g _).mpr ⟨_,rfl⟩⟩

theorem paired (g : (route true).Installed x) (i : Nat) :
    date true (run x) i =
      if block (run x (stamp i)) then stamp i else stamp i+8 := by
  rw [date,done g (slot _ i)]
  cases block (run x (stamp i)) <;> rfl

theorem firstPair (a b : Bool) (east : Row) :
    let x := (route true).board (patch a b east)
    run x 3 2=(a || b) ∧ (date true (run x) 0=8 ↔ a=b) ∧
    (∀c : Bool,date true (changed x 0 c) 0=if !c || (a && b) then 8 else 0) := by
  intro x
  have g : (route true).Installed x := loaded _ _
  have h : operands (run x (stamp 0)) a b := placed _ _ _ _
  have q := slot true 0
  refine ⟨(outputs g q h).2.2.2,?_,fun c => choice g rfl q h c⟩
  rw [paired g]
  rw [show stamp 0=0 by rfl] at h ⊢
  obtain ⟨r,u,v,w,_⟩ := h
  rw [block,data,r,u,v,w]
  cases a <;> cases b <;> decide

end Rule30.DoubleRelay.Bobbin.Track.PulseGap
