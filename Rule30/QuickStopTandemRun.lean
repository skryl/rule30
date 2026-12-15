import Rule30.QuickStopTandem

/-! The two optional changes occur at ticks 22 and 66. With both
writes enabled the trajectory is exactly the single initial orbit. -/
namespace Rule30.Quick.Stop.Free.Port.Tandem

def first (a : Bool) :=
  if a then run initial 22 else Triplet.flip (run initial 22) 26

def second (a b : Bool) :=
  if b then run (first a) 44 else Triplet.flip (run (first a) 44) 23

def path (a b : Bool) (t : Nat) :=
  if t<22 then run initial t
  else if t<66 then run (first a) (t-22)
  else run (second a b) (t-66)

def startA (a : Bool) := if a then raw seed 2 else raw seed 2 ^^^ 2^25
def startB (a b : Bool) := if b then raw (startA a) 4 else raw (startA a) 4 ^^^ 2^22
def packed (a b : Bool) (j : Nat) :=
  if j=0 then seed else if j<3 then raw (startA a) (2*(j-1))
  else raw (startB a b) (2*(j-3))

def command (a b : Bool) (j : Nat) := path a b (22*j)
def rounds (a b : Bool) := 2*(count a b-3)

theorem ordinary (t : Nat) : path true true t=run initial t := by
  simp only [path,first,second,if_true,←run_add]
  split
  · rfl
  split <;> apply congrArg (run initial) <;> omega

theorem replay {z k : Nat} (q : ∀ j<k,Triplet.check (raw z j)=true) :
    run (seedRow z) (11*k)=seedRow (raw z k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,run_add,ih (fun j l => q j (by omega)),Triplet.replay (q k (by omega))]
    rfl

private theorem tests : (∀ j : Fin 2,Triplet.check (raw seed j)=true) ∧
    (∀ a : Bool,∀ j : Fin 4,Triplet.check (raw (startA a) j)=true) ∧
    (∀ a b : Bool,∀ j : Fin 12,j.val<rounds a b →
      Triplet.check (raw (startB a b) j)=true) := by decide +kernel

theorem first_row (a : Bool) : first a=seedRow (startA a) := by
  have r := replay (z:=seed) (k:=2) (fun j l => tests.1 ⟨j,l⟩)
  unfold first initial startA
  rw [show 22=11*2 by decide,r]
  cases a
  · exact Triplet.one _ 25
  rfl

theorem second_row (a b : Bool) : second a b=seedRow (startB a b) := by
  have r := replay (z:=startA a) (k:=4) (fun j l => tests.2.1 a ⟨j,l⟩)
  unfold second startB
  rw [first_row,show 44=11*4 by decide,r]
  cases b
  · exact Triplet.one _ 22
  rfl

theorem bound (a b : Bool) : 5≤count a b ∧ count a b≤9 := by cases a <;> cases b <;> decide

theorem snapshot (a b : Bool) {j : Nat} (l : j≤count a b) :
    command a b j=seedRow (packed a b j) := by
  rw [command,path,packed]
  by_cases v : j=0
  · subst j;rfl
  rw [if_neg (by omega : ¬22*j<22),if_neg v]
  by_cases u : j<3
  · rw [if_pos (by omega : 22*j<66),if_pos u,first_row,
      show 22*j-22=11*(2*(j-1)) by omega]
    exact replay (fun i r => tests.2.1 a ⟨i,by omega⟩)
  rw [if_neg (by omega : ¬22*j<66),if_neg u,second_row,
    show 22*j-66=11*(2*(j-3)) by omega]
  have m := bound a b
  exact replay (fun i r => tests.2.2 a b ⟨i,by omega⟩ (by dsimp [rounds];omega))

end Rule30.Quick.Stop.Free.Port.Tandem
