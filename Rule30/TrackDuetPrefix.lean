import Rule30.TrackDuetBand

namespace Rule30.TrackDuet
open ForwardLoom.B75.Meter
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open HiddenTile.Ivy.Fifo (Word line config)
set_option Elab.async false
set_option maxHeartbeats 450000
open ForwardLoom.Spur (heads)
open Queue (skip production)
open TrackChorus (A Heard)


theorem ordered {D : Dates} (h : Schedule D) {i j : Nat} (a : i<j) : D i<D j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases b : i=j
    · rw [b];exact h.later _
    exact Nat.lt_trans (ih (by omega)) (h.later _)

theorem margin (P : CTS.Program) (u : Word) (k : Nat) :
    plan P u k+scale≤plan P u (k+1) := by
  have a := TrackChorus.growth P u k
  have b := Nat.two_pow_pos (3*k)
  rw [plan,plan,←Nat.mul_succ]
  exact Nat.mul_le_mul_left _ (by omega)

/-- Operational finite film using only pulses through command k. -/
def pending (D : Dates) (k t : Nat) :=
  (List.range (k+1)).any (fun i => D i==t)

def replay (x : Row) (D : Dates) (k : Nat) : Film
  | 0 => x
  | t+1 =>
    let y := replay x D k t
    Rule30.step (if pending D k t then setPin y true else y)

variable {L D : Dates} {k : Nat} (h : Schedule D) (v : ∀i,i≤k → L i=D i)

include h v in
theorem allowed {t : Nat} (a : t<D (k+1)) : pending L k t=true ↔ Fire D t := by
  simp only [pending,List.any_eq_true,List.mem_range,beq_iff_eq]
  constructor
  · rintro ⟨i,b,c⟩
    exact ⟨i,(v _ (by omega)).symm.trans c⟩
  rintro ⟨i,rfl⟩
  have l : i≤k := by
    apply Nat.le_of_not_gt
    intro n
    by_cases e : i=k+1
    · rw [e] at a;omega
    have := ordered h (show k+1<i by omega)
    omega
  exact ⟨i,by omega,v i l⟩

include h v in
theorem saved (x : Row) {t : Nat} (a : t≤D (k+1)) :
    replay x L k t=before x D t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [replay,before]
    have s := allowed h v (show t<D (k+1) by omega)
    by_cases b : Fire D t
    · simp only [ih (by omega),if_pos b,if_pos (s.mpr b)]
    simp only [ih (by omega),if_neg b,if_neg (mt s.mp b)]

theorem onTime {f g : Film} {E T s : Nat} (b : 3*T≤s)
    (l : ∀t,t≤s+3*blockTime → f t=g t) :
    read f E T s=read g E T s := by
  have m (d : Nat) (e : d≤3*blockTime) : mismatch f T d=mismatch g T d := by
    rw [mismatch,mismatch,l _ (by omega),l _ (by omega)]
  have a : offset f T=offset g T := by
    unfold offset
    rw [m _ (by omega),m _ (by omega),m _ (by omega)]
  have c := bound g T
  unfold read site shift base
  rw [a,l _ (by omega),l _ (by omega),l _ (by omega)]

end Rule30.TrackDuet
