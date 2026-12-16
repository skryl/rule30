import Rule30.ForwardLoomTreadlePin

/-! The raw periodic stream 0101... keeps producing three high
first-layer answers. Its second layer is entirely low. Clearing
the oldest answer changes only the next second-layer outcome. -/
namespace Rule30.ForwardLoom.Treadle
open HiddenTile.Holly.Home.Nine

def alt (n : Nat) := decide (n%2=1)
def good : Four := ⟨false,true,false,true⟩
def bad : Four := ⟨false,false,false,true⟩
def Primed (x : Row) := Ready x good alt 0
def Changed (x : Row) := Ready x bad alt 0
def Cold (x : Row) := Ready x empty alt 4

theorem plusTwo (n : Nat) : alt (n+2)=alt n := by rw [alt,alt,Nat.add_mod_right]
theorem plusFour (n : Nat) : alt (n+4)=alt n := (plusTwo (n+2)).trans (plusTwo n)

theorem initialStates : station good=0 ∧ station bad=3 := by decide +kernel

theorem regular (n : Nat) : history good alt (2*n)=good := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,history,history,ih,show alt (2*n+1)=true by
      rw [alt,decide_eq_true (by omega)],show alt (2*n)=false by
      rw [alt,decide_eq_false (by omega)]]
    rfl

theorem reset (n : Nat) : history bad alt (n+2)=history good alt n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [show n+1+2=n+2+1 by omega,history,ih,plusTwo,history]

theorem start (n : Nat) : history empty alt (n+4)=history good alt n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [show n+1+4=n+4+1 by omega,history,ih,plusFour,history]

theorem always (n : Nat) : hit good alt n=false := by
  let k := n/2
  have e : n=2*k ∨ n=2*k+1 := by unfold k;omega
  have a : alt (2*k)=false := by rw [alt,decide_eq_false (by omega)]
  have b : alt (2*k+1)=true := by rw [alt,decide_eq_true (by omega)]
  rcases e with h|h
  · rw [h,hit,regular,a];rfl
  rw [h,hit,history,regular,a,b];rfl

theorem once (n : Nat) : hit bad alt n=true ↔ n=0 := by
  cases n with
  | zero => decide +kernel
  | succ n =>
    cases n with
    | zero => decide +kernel
    | succ n =>
      rw [hit,reset,plusTwo,←hit,always]
      simp

theorem quiet (n : Nat) (l : 4≤n) : hit empty alt n=false := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Nat.add_comm,hit,start,plusFour]
  exact always _

theorem date (t : Nat) : dated bad alt 0 t ↔ t=197544 := by
  have e : anchor (event bad alt 0)=197544 := by decide +kernel
  constructor
  · rintro ⟨n,_,l,h⟩
    rw [(once n).mp l,e] at h
    exact h
  exact fun g => ⟨0,by decide,(once 0).mpr rfl,g.trans e.symm⟩

variable {x : Row}

theorem Cold.silent (g : Cold x) (t : Nat) : ¬found x t ∧ ¬detector.fires (run x t) := by
  obtain ⟨a,b⟩ := Ready.alarm g t
  rw [a,b,and_self]
  rintro ⟨n,l,u,_⟩
  rw [quiet n l] at u
  contradiction

theorem Primed.silent (g : Primed x) (t : Nat) : ¬found x t ∧ ¬detector.fires (run x t) := by
  obtain ⟨a,b⟩ := Ready.alarm g t
  rw [a,b,and_self]
  rintro ⟨n,_,u,_⟩
  rw [always] at u
  contradiction

theorem Changed.exact (g : Changed x) (t : Nat) :
    (found x t ↔ t=197544) ∧ (detector.fires (run x t) ↔ t=197544) := by
  obtain ⟨a,b⟩ := Ready.alarm g t
  exact ⟨a.trans (date _),b.trans (date _)⟩

end Rule30.ForwardLoom.Treadle
