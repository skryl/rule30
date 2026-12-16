import Rule30.CouplerSurgeVeto

/-! No artificial release is needed to produce long trains.
Every later genuine launch is a carrier of the selected low
command through a longer corridor. -/
namespace Rule30.Coupler.Surge
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Track (machine)
open Rotor.Front.Pair.Compass
open Queue (Panel panel launch)
open Queue.Flare.Focus.Path (elapsed reaches)
open Weave.QueueRun (seed)
open Return (prog atStep)
open Beacon (Fires tap)
open HeadContact (Clear)
set_option maxHeartbeats 320000
set_option maxRecDepth 6200
set_option Elab.async false

variable {P u : Word} {j : Nat} {b : Bool}
open Queue.Flare.Focus.Path (state live successor)

def age (P u : Word) (i : Nat) := elapsed (prog P) (Weave.input u) i

theorem shifts {k : Nat} (h : live (prog P) (Weave.input u) (k+1)) :
    age P u k < age P u (k+1) := by
  have x := (reaches h).2
  have y := (reaches (p:=prog P) (w:=Weave.input u) (k:=k)
    (fun i l => h i (by omega))).2
  rw [successor,show 3*(k+1)=3*k+3 by omega] at x
  have n := h k (by omega)
  cases z : state (prog P) (Weave.input u) k with
  | mk i w =>
    rw [z] at x y n
    cases w with
    | nil => exact False.elim (n rfl)
    | cons b w =>
      have g : ∃v,(CTS.next (⟨i,b::w⟩ : CTS.Config (prog P))).tape=w++v := by
        cases b
        · exact ⟨[],(List.append_nil _).symm⟩
        exact ⟨_,rfl⟩
      obtain ⟨v,e⟩ := g
      rw [e,Queue.added,←Queue.pop (3*k) b w] at x
      change _=launch (3*k) (b::w) at y
      have := Queue.positive (3*k) b
      unfold age;omega

theorem earliest (f : Fires P u j false) : age P u (j+1)=mark P u j := by
  have z : launch 0 (Weave.input u)+age P u j=launch (3*j) (atStep P u j) :=
    (reaches (p:=prog P) (w:=Weave.input u) (k:=j) (fun i l => f.1 _ (by omega))).2
  have y : launch 0 (Weave.input u)+age P u (j+1)=
      launch (3*(j+1)) (atStep P u (j+1)) := (reaches f.1).2
  obtain ⟨v,e,g⟩ := f.2.2
  rw [show 3*(j+1)=3*j+3 by omega,g,if_neg (by decide),List.append_nil,
    ←Queue.pop (3*j) false v,←e,←z,Nat.add_assoc] at y
  exact Nat.add_left_cancel y

theorem after {k : Nat} (f : Fires P u j false)
    (h : live (prog P) (Weave.input u) k) (l : j<k) :
    mark P u j≤age P u k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|e
    · exact Nat.le_of_eq (earliest f).symm
    exact Nat.le_trans (ih (fun i b => h _ (by omega)) e) (Nat.le_of_lt (shifts h))

theorem carries {k : Nat} (f : Fires P u j false)
    (h : live (prog P) (Weave.input u) k) (l : j<k) :
    ∃n, age P u k=mark P u j+scale j*n ∧
      board P u j n=(plate P).deck (3*k) (atStep P u k) := by
  have e := after f h l
  have y : launch 0 (Weave.input u)+age P u k=launch (3*k) (atStep P u k) :=
    (reaches h).2
  obtain ⟨m,_,z⟩ := aligned f 0
  rw [bias,if_neg (by decide),Nat.add_zero] at z
  have u₁ : scale j ∣ launch 0 (Weave.input u)+mark P u j := ⟨_,z⟩
  have u₂ : scale j ∣ launch 0 (Weave.input u)+age P u k := by
    rw [y]
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : 3*j+3≤3*k)) (Queue.aligned ..)
  rw [←Nat.add_sub_of_le e,←Nat.add_assoc] at u₂
  obtain ⟨n,v⟩ := (Nat.dvd_add_iff_right u₁).mpr u₂
  have t : age P u k=mark P u j+scale j*n := by rw [←v,Nat.add_sub_of_le e]
  refine ⟨n,t,?_⟩
  change (plate P).after ((Queue.code (prog P)).row (Weave.input u)) (mark P u j+scale j*n)=_
  rw [←t,Queue.encoded,Queue.install,Panel.deck]
  change (plate P).after ((plate P).stream _) _=_
  rw [Panel.clock,y];rfl

theorem physical {k : Nat} (f : Fires P u j false)
    (h : live (prog P) (Weave.input u) k) (l : j<k) :
    ∃n, tick P u j n=(plate P).P*age P u k ∧
      Train P u j n ((3*k-(3*j+3))/2) := by
  obtain ⟨n,e,v⟩ := carries f h l
  refine ⟨n,by rw [tick,e],long ?_⟩
  rw [v,Panel.deck,Panel.reset]
  exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (by unfold rank;omega)) (Queue.aligned ..)

end Rule30.Coupler.Surge
