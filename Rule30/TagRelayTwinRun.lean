import Rule30.TagRelayTwinAlarm

/-! Two restricted simulations on the very same initial row. Both
include the literal two-site startup in the simulation relation. -/
namespace Rule30.TagRelay.Veto.Twin
open HiddenTile HiddenTile.Holly
open HiddenTile.Holly.Home hiding date
open Rotor.Front.Pair.Compass.Siren (after add)
open QueueVeto (p trial)
open Pins (date)

def west (r s : Nat) := Radix.Station.deck (script r s) 0
def board (r s : Nat) (a b : Bool) := Pins.face (west r s) a b
def Ready (x : Row) (r s : Nat) (a b : Bool) := Loaded (run x 78) r s a b
def signal (r s : Nat) (a b u : Bool) (t : Nat) :=
  ∃k,t=date k ∧ due r s u k ∧ status r s a b u k
def goal (u : Bool) (c : QueueVeto.State) := if u then CTS.halted c else p.marked c

variable {x : Row} {r s k t : Nat} {a b u : Bool}

theorem installed (r s : Nat) (a b : Bool) : Ready (board r s a b) r s a b :=
  Pins.restored _ _ _

theorem Ready.pin (g : Ready x r s a b) (k : Nat) :
    run x (Prefix.event k) 1184=head (after (beginAt r s a b) k) := by
  rw [Prefix.event,run_add]
  exact Loaded.pin g k

theorem Ready.early (g : Ready x r s a b) (l : t<78) : ¬found x t := by
  apply Pins.early (i:=Head.triple a b true) _ _ l
  · intro j v
    have z := Radix.Station.Ready.hears g 0 j v
    rw [←run_add,←Nat.add_assoc,show 78+anchor 0=1043 by decide] at z
    exact z
  have z := (Radix.Station.Ready.round g).blank
  rw [←run_add] at z
  exact z

theorem Ready.spatial (g : Ready x r s a b) (u : Bool) (t : Nat) :
    (alarm u).fires (run x t) ↔ signal r s a b u t := by
  by_cases l : t<78
  · refine iff_of_false (fun h => g.early l (confirmed (Scope.short h))) ?_
    rintro ⟨k,rfl,_⟩;unfold date at l;omega
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
  rw [run_add,Loaded.spatial g]
  simp only [hit,signal,date,Nat.add_left_cancel_iff]

theorem Ready.temporal (g : Ready x r s a b) (u : Bool) (t : Nat) :
    heard u x t ↔ signal r s a b u t := by
  by_cases l : t<78
  · refine iff_of_false (fun h => g.early l (Scope.quick h)) ?_
    rintro ⟨k,rfl,_⟩;unfold date at l;omega
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
  have e : heard u x (78+w) ↔ heard u (run x 78) w := by
    simp only [heard,Scope.heard,Nat.add_assoc,run_add]
  rw [e,Loaded.temporal g]
  simp only [hit,signal,date,Nat.add_left_cancel_iff]

theorem Ready.prompt (g : Ready x r s a b) (e : goal u (after (beginAt r s a b) k)) :
    ∃t,date k≤t ∧ t≤date (k+4) ∧ (alarm u).fires (run x t) := by
  cases u
  · obtain ⟨rfl,v⟩ := (detected r s a b k).mp e
    refine ⟨date (done r s),by unfold date anchor period Veto.done;omega,
      by unfold date anchor period Veto.done;omega,(g.spatial _ _).mpr ?_⟩
    exact ⟨_,rfl,⟨Nat.le_refl _,by rw [Nat.sub_self];rfl⟩,v⟩
  obtain ⟨t,l,d,h⟩ := Loaded.due g (k:=k) e
  exact ⟨78+t,Nat.add_le_add_left l _,Nat.add_le_add_left d _,by rw [run_add];exact h⟩

theorem Ready.explains (g : Ready x r s a b) (h : (alarm u).fires (run x t)) :
    ∃j,date j≤t ∧ goal u (after (beginAt r s a b) j) := by
  obtain ⟨j,rfl,d,v⟩ := (g.spatial _ _).mp h
  cases u
  · refine ⟨trial r s,?_,(detected r s a b (trial r s)).mpr ⟨rfl,v⟩⟩
    have l := d.1
    unfold Veto.done at l
    unfold date anchor period;omega
  exact ⟨j,Nat.le_refl _,v⟩

def clock (k : Nat) := if k=0 then 0 else 78+period*k

def Related (u : Bool) (c : QueueVeto.State) (y : Row) :=
  ∃x r s a b k, Ready x r s a b ∧ c=after (beginAt r s a b) k ∧
    y=run x (clock k) ∧ ∀j,j<k → ¬goal u (after (beginAt r s a b) j)

def simulation (u : Bool) : Simulation (@CTS.next p.prog) (goal u) (alarm u) where
  Rel := Related u
  finish := by
    rintro _ _ ⟨x,r,s,a,b,k,g,rfl,rfl,_⟩ h
    obtain ⟨t,l,_,f⟩ := g.prompt h
    refine ⟨t-clock k,?_⟩
    rw [←run_add,Nat.add_sub_of_le (show clock k≤t by unfold clock date anchor at *;split <;> omega)]
    exact f
  advance := by
    rintro _ _ ⟨x,r,s,a,b,k,g,rfl,rfl,prior⟩ h
    have e : clock k<clock (k+1) := by unfold clock period;split <;> split <;> omega
    refine ⟨clock (k+1)-clock k,by omega,⟨x,r,s,a,b,k+1,g,?_,?_,?_⟩,?_⟩
    · rw [add];rfl
    · rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt e)]
    · intro i l
      by_cases d : i=k
      · subst i;exact h
      exact prior _ (by omega)
    intro i l v
    rw [←run_add] at v
    obtain ⟨j,w,d⟩ := g.explains v
    have q : j≤k := by
      have z : clock k+i<clock (k+1) := by omega
      rw [show clock (k+1)=78+period*(k+1) by rw [clock,if_neg (by omega)]] at z
      unfold date anchor period at *
      omega
    by_cases f : j=k
    · subst j;exact h d
    exact prior _ (by omega) d

theorem Ready.init (g : Ready x r s a b) (u : Bool) : (simulation u).Rel (beginAt r s a b) x :=
  ⟨x,r,s,a,b,0,g,rfl,rfl,fun _ q => False.elim (by omega)⟩

theorem Ready.both (g : Ready x r s a b) :
    ((alarm false).eventually x ↔ Halts CTS.next p.marked (beginAt r s a b)) ∧
    ((alarm true).eventually x ↔ Halts CTS.next CTS.halted (beginAt r s a b)) :=
  ⟨((simulation false).correct (g.init false)).symm,((simulation true).correct (g.init true)).symm⟩

end Rule30.TagRelay.Veto.Twin
