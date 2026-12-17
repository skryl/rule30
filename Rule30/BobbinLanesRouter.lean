import Rule30.BobbinLanesCube

/-!
Conversely, any three input streams can be interleaved. One
of three initial packet choices selects the residue class to be
tested. A true bit on that lane suffices to trip the same alarm.
-/
namespace Rule30.ForwardLoom.Bobbin.Lanes
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Four
open HiddenTile.Holly.Home.Four.Station
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000
open HiddenTile.Ivy.Fifo (Word)

abbrev Channel := Fin 3
abbrev Data := Channel → Nat → Bool
def merge (f : Data) : Program := fun k => f ⟨k%3,by omega⟩ (k/3)
def key (c : Channel) : Word := [true,decide (c=2),decide (c≠0)]
def select (c : Channel) := Queue.input (key c)

theorem table (c : Channel) :
    Viable (select c) ∧ offset (select c)=(3-c.val)%3 ∧
    (select c=0 ↔ c.val=0) ∧ select c≠5 := by
  decide +revert +kernel

variable {x : Row} {f : Data} {c : Channel}

theorem critical (f : Data) (c : Channel) (k : Nat) :
    Hit (merge f) 0 (select c) k ↔ k%3=c.val ∧ f c (k/3)=true := by
  obtain ⟨_,a,b,d⟩ := table c
  cases k with
  | zero =>
    rw [zero,b]
    by_cases h : c.val=0
    · have e : c=0 := Fin.ext h
      subst c
      simp [merge,show select 0≠5 by decide]
    simp [d,h,Ne.symm h]
  | succ k =>
    rw [lane (by omega),a,Nat.zero_add]
    have w : ((3-c.val)%3+(k+1))%3=0 ↔ (k+1)%3=c.val := by omega
    rw [w]
    by_cases h : (k+1)%3=c.val
    · have e : (⟨(k+1)%3,by omega⟩ : Channel)=c := Fin.ext h
      unfold merge
      rw [e]
    simp [h]

theorem routed (g : Station.Ready x (merge f) 0 (select c)) (t : Nat) :
    detector.fires (run x t) ↔
      ∃ j r,f c j=true ∧ t=anchor (3*j+c.val+2+r) := by
  have v := (table c).1
  rw [atTick g]
  simp only [Over,v,v.1,v.2,false_and,false_or,true_and,critical]
  constructor
  · rintro ⟨k,e,w,l,q,d⟩
    exact ⟨w/3,k-(w+2),d,by rw [show 3*(w/3)+c.val+2+(k-(w+2))=k by omega];exact e⟩
  rintro ⟨j,r,h,e⟩
  refine ⟨_,e,3*j+c.val,by omega,by omega,?_⟩
  rw [show (3*j+c.val)/3=j by omega];exact h

theorem disjunction (g : Station.Ready x (merge f) 0 (select c)) :
    detector.eventually x ↔ ∃ j,f c j=true := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨j,_,z,_⟩ := (routed g _).mp h
    exact ⟨_,z⟩
  rintro ⟨j,h⟩
  exact ⟨_,(routed g _).mpr ⟨j,0,h,rfl⟩⟩

theorem finite {m : Nat} (quiet : ∀ c j,m≤j → f c j=false) :
    ∃ e : Encoding,∀ c : Channel,
      Station.Ready (e.row (key c)) (merge f) 0 (select c) ∧
      (detector.eventually (e.row (key c)) ↔ ∃ j<m,f c j=true) := by
  have h : Repeats (merge f) (3*m) 1 := by
    refine ⟨by decide,?_⟩
    intro k l
    unfold merge
    rw [quiet _ _ (by omega),quiet _ _ (by omega)]
  obtain ⟨e,d⟩ := Station.periodic h
  refine ⟨e,fun c => ⟨d _,?_⟩⟩
  have g : Station.Ready (e.row (key c)) (merge f) 0 (select c) := d _
  rw [disjunction g]
  constructor
  · rintro ⟨j,q⟩
    refine ⟨j,?_,q⟩
    apply Decidable.byContradiction
    intro u
    rw [quiet _ _ (by omega)] at q
    contradiction
  rintro ⟨j,_,q⟩
  exact ⟨_,q⟩

end Rule30.ForwardLoom.Bobbin.Lanes
