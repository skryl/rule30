import Rule30.DoubleRelayBobbinTrackStrideFold

/-! An eight-rule installation with nineteen ones in its variable payload. The live inputs eventually have only X(1) records. The odd factor in their population excludes extinction. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Nineteen
open HiddenTile.Ivy.Fifo (Word)
open Weave (State)
set_option Elab.async false
variable {x y : Bool} {s : State} {w : Word} {t j n : Nat}

def full (n : Nat) : Word := List.replicate n true
def P := full 19
def input (x y : Bool) : Word := [false,false,x,false,false,false,y,false,false]
def start (x y : Bool) := boundary P (input x y)
def date (i : Nat) := 330+144*i

theorem request (x y : Bool) (i : Nat) :
    Stride.date P (input x y) i=date i := by
  change 8*(5*9-4+(19-1)*i)+2=330+144*i
  omega

private theorem halves (n : Nat) : thin (full n)=full ((n+1)/2) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | n+2 =>
      have h : full (n+2)=true::true::full n := by simp only [full,List.replicate_succ]
      rw [h,thin,ih n (by omega),show (n+2+1)/2=(n+1)/2+1 by omega]
      simp only [full,List.replicate_succ]

private theorem grows (n : Nat) : (full n).flatMap (emit P)=full (19*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show full (n+1)=true::full n by simp [full,List.replicate_succ],
      List.flatMap_cons,ih,show emit P true=full 19 from rfl,Nat.mul_succ,Nat.add_comm]
    simp only [full,List.replicate_append_replicate]

/-- A phase-zero tape keeps an odd divisor during exact halving.
Phase one expands to a positive multiple of nineteen. -/
def Alive (s : State) :=
  ∃k,s.2=full k ∧ 2≤k ∧ (s.1=true ∨ k%5=0 ∨ k%19=0)

theorem stable (h : Alive s) : Alive ((machine P).turn s) := by
  obtain ⟨p,u⟩ := s
  obtain ⟨k,r,l,f⟩ := h
  change u=full k at r
  subst u
  cases p
  · rw [halve,halves,show (full k).length=k by simp [full]]
    change false=true ∨ k%5=0 ∨ k%19=0 at f
    simp only [Bool.false_eq_true,false_or] at f
    refine ⟨_,rfl,by omega,?_⟩
    change decide (k%2=1)=true ∨ _
    rw [decide_eq_true_eq]
    rcases f with f|f <;> omega
  rw [substitute,show (full k).tail=full (k-1) by simp [full,List.tail_replicate],halves,grows]
  exact ⟨_,rfl,by omega,.inr (.inr (by omega))⟩

theorem survives (h : Alive s) : ¬Weave.Stops (machine P).compile s := by
  have a : ∀i,Alive ((machine P).state s i) := by
    intro i
    induction i with
    | zero => exact h
    | succ i ih => exact stable ih
  rw [Weave.Machine.terminal]
  rintro ⟨i,z⟩
  obtain ⟨k,u,l,_⟩ := a i
  rw [z] at u
  have d := congrArg List.length u
  simp only [full,List.length_nil,List.length_replicate] at d
  omega

end Rule30.DoubleRelay.Bobbin.Track.Nineteen
