import Rule30.ForwardLoomBobbinClash

/-! Put arbitrary comparisons next to one another. They can finish in
any order. The complete residual word repeats every two generations. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Clash
open HiddenTile.Ivy.Fifo (Word)

/-- Compare all entries of the list against one deadline. -/
structure Test where
  args : List Nat
  due : Nat
deriving Repr

def seed (ps : List Test) := ps.flatMap fun p => frame p.args p.due
def row (ps : List Test) (n : Nat) := ps.flatMap fun p => cells p.args p.due n

theorem init (ps : List Test) : nums (seed ps)=row ps 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [seed,List.flatMap_cons,←seed,nums,List.map_append,←nums,←nums,ih]
    simp only [row,List.flatMap_cons,cells,start]

theorem step (ps : List Test) (n : Nat) :
    send 0 (row ps n)=⟨0,row ps (n+1)⟩ := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [row,List.flatMap_cons,←row,send.append,follows,ih]
    rfl

theorem run (ps : List Test) (n : Nat) :
    turns ⟨0,nums (seed ps)⟩ n=⟨0,row ps n⟩ := by
  induction n with
  | zero => rw [turns,init]
  | succ n ih => rw [turns,ih,turn,step]

def deadline : List Test → Nat
  | [] => 0
  | p::ps => max p.due (deadline ps)

/-- The ordered backlog after every deadline, including the current
parity of each witness. -/
def output (ps : List Test) (n : Nat) : Word :=
  ps.flatMap fun p => alternate (bank (late p.args p.due)) (n-(p.due+1))

theorem result (ps : List Test) (n : Nat) (h : deadline ps<n) :
    row ps n=escaped (output ps n) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [deadline] at h
    have a := expiry p.args p.due (n-(p.due+1))
    rw [Nat.add_sub_of_le (by omega)] at a
    rw [row,List.flatMap_cons,←row,a,ih (by omega)]
    simp only [output,List.flatMap_cons,escaped,List.map_append]

theorem stable (ps : List Test) (n : Nat) (h : deadline ps<n) :
    row ps (n+2)=row ps n := by
  rw [result _ _ (by omega),result _ _ h]
  apply congrArg escaped
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [deadline] at h
    have a : n+2-(p.due+1)=n-(p.due+1)+2 := by omega
    rw [output,List.flatMap_cons,←output,a,two,ih (by omega)]
    rfl

theorem wrap_length (w : Word) : (wrap w).length=6*w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [wrap,List.flatMap_cons,←wrap,List.length_append,
        show (chunk b).length=6 by cases b <;> rfl,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem timer_length (k i : Nat) : (timer k i).length=k*6^i := by
  induction i with
  | zero => simp [timer]
  | succ i ih =>
    rw [timer,wrap_length,ih,Nat.pow_succ,Nat.mul_comm 6 (k*6^i),Nat.mul_assoc]

def cost (i j : Nat) := if j<i then 5*6^(i-(j+1)) else 0

def mass (xs : List Nat) (j : Nat) := (xs.map (fun i => cost i j)).sum

theorem mass_cons (i : Nat) (xs : List Nat) (j : Nat) :
    mass (i::xs) j=cost i j+mass xs j := by simp [mass]

theorem mass_zero (xs : List Nat) (j : Nat) :
    mass xs j=0 ↔ ∀i∈xs,i≤j := by
  induction xs with
  | nil => simp [mass]
  | cons i xs ih =>
    have a : cost i j=0 ↔ i≤j := by
      by_cases h : j<i
      · simp [cost,h,Nat.not_le.mpr h]
        exact Nat.ne_of_gt (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
      simp [cost,h,Nat.le_of_not_lt h]
    simp [mass_cons,a,ih]

theorem roll (xs : List Nat) (j : Nat) :
    mass (tick xs) j=mass xs (j+1) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    cases i with
    | zero => simp [tick,ih,mass_cons,cost]
    | succ i =>
      have h : cost i j=cost (i+1) (j+1) := by simp [cost]
      rw [tick,mass_cons,mass_cons,h,ih]

theorem leftover (xs : List Nat) (j : Nat) :
    (bank (late xs j)).length=mass xs j := by
  induction j generalizing xs with
  | zero =>
    rw [late]
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      cases i with
      | zero => simp [tick,ih,mass_cons,cost]
      | succ i =>
        rw [tick,bank,List.flatMap_cons,←bank,List.length_append,timer_length,ih,mass_cons]
        simp [cost]
  | succ j ih => rw [late,ih,roll]

theorem alternate_length (w : Word) (n : Nat) : (alternate w n).length=w.length := by
  induction n with
  | zero => rfl
  | succ n ih => rw [alternate,List.length_map,ih]

def total (ps : List Test) := (ps.map fun p => mass p.args p.due).sum

theorem count (ps : List Test) (n : Nat) (h : deadline ps<n) :
    (row ps n).length=total ps := by
  rw [result _ _ h,escaped,List.length_map]
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [deadline] at h
    rw [output,List.flatMap_cons,←output,List.length_append,alternate_length,leftover,ih (by omega)]
    simp [total]

def Passes (ps : List Test) := ∀p∈ps,∀i∈p.args,i≤p.due

theorem clear (ps : List Test) : total ps=0 ↔ Passes ps := by
  induction ps with
  | nil => simp [total,Passes]
  | cons p ps ih =>
    rw [show total (p::ps)=mass p.args p.due+total ps by simp [total], Nat.add_eq_zero_iff,
      mass_zero,ih]
    simp [Passes]

theorem check (ps : List Test) : drains ⟨0,nums (seed ps)⟩ ↔ Passes ps := by
  rw [←clear]
  constructor
  · rintro ⟨n,h⟩
    rw [run] at h
    change row ps n=[] at h
    have a (k : Nat) : row ps (n+k)=[] := by
      induction k with
      | zero => exact h
      | succ k ih =>
        have b := step ps (n+k)
        rw [ih,send.nil] at b
        exact congrArg State.ones b.symm
    rw [←count ps (n+(deadline ps+1)) (by omega),a]
    rfl
  intro h
  refine ⟨deadline ps+1,?_⟩
  rw [run]
  exact List.length_eq_zero_iff.mp ((count _ _ (by omega)).trans h)

end Rule30.ForwardLoom.Bobbin.Fifo.Clash
