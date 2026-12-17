import Rule30.BobbinLoopResult

/-!
Classification of the stationary controller used by the six-site
loop. An arbitrary infinite program may choose either operation
at each turn. Up to absorption, it can only interrupt one of three
phases of a fixed live cycle.
-/
namespace Rule30.ForwardLoom.Bobbin.Lanes
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Four
open HiddenTile.Holly.Home.Four.Station
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000

def Viable (i : Value) := i≠2 ∧ i≠4
instance (i : Value) : Decidable (Viable i) := by unfold Viable;infer_instance

def offset (i : Value) : Nat := [0,2,0,1,0,0,1,2][i.val]!
def slot (u : Nat) : Value := if u%3=0 then 0 else if u%3=1 then 3 else 1
def nominal (i : Value) (k : Nat) := if k=0 then i else slot (offset i+k)

def Interrupt (i : Value) (b : Bool) := i=0 ∧ b=true ∨ i=5 ∧ b=false
instance (i : Value) (b : Bool) : Decidable (Interrupt i b) := by unfold Interrupt;infer_instance

def Hit (p : Program) (n : Nat) (i : Value) (k : Nat) :=
  Interrupt (nominal i k) (p (n+k))

def Clear (p : Program) (n : Nat) (i : Value) (k : Nat) :=
  ∀ j<k,¬Hit p n i j

def Over (p : Program) (n : Nat) (i : Value) (k : Nat) :=
  i=4 ∨ (i=2 ∧ 1≤k) ∨ (Viable i ∧ ∃ j,j+2≤k ∧ Hit p n i j)

variable {i : Value} {p : Program} {n k : Nat}

theorem viable (h : Viable i) (k : Nat) : Viable (nominal i k) := by
  rw [nominal]
  split
  · exact h
  unfold slot
  split <;> first | decide | split <;> decide

theorem moves (h : Viable i) (k : Nat) (b : Bool) :
    Station.next b (nominal i k)=
      if Interrupt (nominal i k) b then 2 else nominal i (k+1) := by
  cases k with
  | zero => decide +revert +kernel
  | succ k =>
    simp only [nominal,Nat.succ_ne_zero,if_false]
    have r : (offset i+(k+1))%3=0 ∨ (offset i+(k+1))%3=1 ∨
        (offset i+(k+1))%3=2 := by omega
    rcases r with u|u|u
    · have a : slot (offset i+(k+1))=0 := by simp [slot,u]
      have c : slot (offset i+(k+1+1))=3 := by
        simp [slot,show (offset i+(k+1+1))%3=1 by omega]
      rw [a,c];cases b <;> decide
    · have a : slot (offset i+(k+1))=3 := by simp [slot,u]
      have c : slot (offset i+(k+1+1))=1 := by
        simp [slot,show (offset i+(k+1+1))%3=2 by omega]
      rw [a,c];cases b <;> decide
    have a : slot (offset i+(k+1))=1 := by simp [slot,u]
    have c : slot (offset i+(k+1+1))=0 := by
      simp [slot,show (offset i+(k+1+1))%3=0 by omega]
    rw [a,c];cases b <;> decide

theorem clean (v : Viable i) (u : Clear p n i k) :
    state (maps p) n i k=nominal i k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := u k (by omega)
    unfold Hit at h
    rw [state,ih (fun _ l => u _ (by omega)),maps,moves v,if_neg h]

theorem shape (v : Viable i) (p : Program) (n k : Nat) :
    state (maps p) n i k=nominal i k ∨ state (maps p) n i k=2 ∨ state (maps p) n i k=4 := by
  induction k with
  | zero => exact .inl rfl
  | succ k ih =>
    rw [state,maps]
    rcases ih with a|a|a
    · rw [a,moves v]
      split <;> simp
    · rw [a];cases p (n+k) <;> exact .inr (.inr rfl)
    rw [a];cases p (n+k) <;> exact .inr (.inr rfl)

theorem ends (v : Viable i) {j : Nat} (hit : Hit p n i j) (l : j+2≤k) :
    state (maps p) n i k=4 := by
  have u : state (maps p) n i (j+2)=4 := by
    rw [state,state,maps,maps]
    rcases shape v p n j with a|a|a
    · unfold Hit at hit
      rw [a,moves v,if_pos hit]
      cases p (n+(j+1)) <;> rfl
    · rw [a];cases p (n+j) <;> cases p (n+(j+1)) <;> rfl
    rw [a];cases p (n+j) <;> cases p (n+(j+1)) <;> rfl
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
  clear l
  induction r with
  | zero => exact u
  | succ r ih =>
    rw [←Nat.add_assoc,state,maps,ih]
    cases p (n+(j+2+r)) <;> rfl

theorem classify (p : Program) (n : Nat) (i : Value) (k : Nat) :
    state (maps p) n i k=4 ↔ Over p n i k := by
  by_cases g : i=4
  · subst i;simp [stopped,Over]
  by_cases d : i=2
  · subst i;simp [atRest,Over,Viable]
  have v : Viable i := ⟨d,g⟩
  simp only [Over,v,g,d,false_and,false_or,true_and]
  constructor
  · intro eq
    apply Classical.byContradiction
    intro bad
    cases k with
    | zero => exact g eq
    | succ k =>
      have a : Clear p n i k := fun j l z => bad ⟨j,by omega,z⟩
      rw [state,maps,clean v a,moves v] at eq
      split at eq
      · exact (by decide : (2:Value)≠4) eq
      exact (viable v _).2 eq
  rintro ⟨j,l,h⟩
  exact ends v h l

end Rule30.ForwardLoom.Bobbin.Lanes
