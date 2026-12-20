import Rule30.HiddenFollowReturnLogic

/-!
A finite eastern word followed by zeros can be evolved exactly on
every ray at or east of its origin. The western side is arbitrary.
The certificate checks both arrival in the relay and the first
departure from the two-bit idle trace, nine ticks later.
-/
namespace Rule30.HiddenFollow.Loop.Refire
open HiddenTile HiddenTile.Relay
open Ruler (frame)

def East (x : Row) (j : Int) (p : Nat) : Prop :=
  ∀ i : Nat, x (j+↑i)=p.testBit i

def waits : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | t+1, c, p =>
    decide (p%4=clock false c%4) && waits t (c+1) (tick p)

def accepts (p t i : Nat) (c : Nat := 50) : Bool :=
  waits (t+9) c p && decide ((play p (t+9))%4=0 ∧ clock false (c+(t+9))%4=3 ∧
    (c+t)%17=0 ∧ i<Relay.seam.count ∧
    (play p t)%2^(Relay.seam.width i)=Relay.seam.value i)

def Break (x : Row) (j : Int) (t : Nat) (c : Nat := 50) : Prop :=
  (∀ k<t+9, Strip (frame x k) j 2 (clock false (c+k)%4)) ∧
  Strip (frame x (t+9)) j 2 0 ∧ clock false (c+(t+9))%4=3

def Pulse (x : Row) (j : Int) (t : Nat) (c : Nat := 50) : Prop :=
  Break x j t c ∧ Relay.seam.On (frame x t) j

variable {p n i t c : Nat} {x : Row} {j : Int} {w : Data}

theorem East.track (h : East x j p) (t : Nat) : East (frame x t) j (play p t) := by
  induction t with
  | zero => rw [Ruler.origin];exact h
  | succ t ih =>
    intro k
    rw [advance,play,tick_bit,ih,show j+↑k+1=j+↑(k+1:Nat) by omega,
      show j+↑k+2=j+↑(k+2:Nat) by omega,ih,ih]

theorem East.strip (h : East x j p) (n : Nat) : Strip x j n (p%2^n) := by
  intro k l
  rw [h,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]

theorem waited (h : waits n c p=true) (l : t<n) : play p t%4=clock false (c+t)%4 := by
  induction n generalizing c p t with
  | zero => omega
  | succ n ih =>
    rw [waits,Bool.and_eq_true,decide_eq_true_eq] at h
    cases t with
    | zero => exact h.1
    | succ t =>
      rw [←commute,show c+(t+1)=c+1+t by omega]
      exact ih h.2 (by omega)

theorem East.pulse (h : East x j p) (d : accepts p t i c=true) : Pulse x j t c := by
  rw [accepts,Bool.and_eq_true,decide_eq_true_eq] at d
  obtain ⟨g,f,z,_,m,v⟩ := d
  refine ⟨⟨fun k l => ?_,?_,z⟩,i,m,?_⟩
  · rw [←waited g l]
    exact (h.track k).strip 2
  · rw [←f]
    exact (h.track _).strip 2
  · rw [←v]
    exact (h.track _).strip _

theorem Break.lower (h : Break x j t c) (a : Cold x j w c) (l : n≤t) :
    Cold (frame x n) j w (c+n) := by
  induction n with
  | zero => rw [Ruler.origin];exact a
  | succ n ih =>
    exact progress (ih (by omega)) (h.1 n (by omega)) (by decide) (Nat.mod_mod _ _)

theorem East.warm (h : East x j p) (a : Cold x j w c) (d : accepts p t i c=true) :
    Warm (frame x t) j w := by
  have y := h.pulse d
  rw [accepts,Bool.and_eq_true,decide_eq_true_eq] at d
  exact ⟨rephase (y.1.lower a (Nat.le_refl t)) d.2.2.2.1,y.2⟩

end Rule30.HiddenFollow.Loop.Refire
