import Rule30.CompassTriadModel

/-!
Finite counting for bounded generations and for the phase experiment.
Only a numerical injection on the inspected prefix is required.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Triad

variable {α : Type} {f : α → α} {x : α} {n m : Nat}

theorem iterateAdd (f : α → α) (x : α) (m n : Nat) :
    iterateSource f x (m+n)=iterateSource f (iterateSource f x m) n := by
  induction m generalizing x with
  | zero => rw [Nat.zero_add];rfl
  | succ m ih => rw [Nat.succ_add,iterateSource];exact ih _

theorem numbers (r : Nat → Nat) (n m : Nat) (b : ∀ i<n, r i<m)
    (u : ∀ i j, i<n → j<n → r i=r j → i=j) : n≤m := by
  induction n generalizing m r with
  | zero => omega
  | succ n ih =>
    let s := fun i => if r (i+1)<r 0 then r (i+1) else r (i+1)-1
    have c := b 0 (by omega)
    have d (i : Nat) (hi : i<n) : r (i+1)≠r 0 :=
      fun e => Nat.succ_ne_zero i (u _ _ (by omega) (by omega) e)
    suffices n≤m-1 by omega
    apply ih s
    · intro i v
      have := d i v
      have := b (i+1) (by omega)
      unfold s;split <;> omega
    intro i j hi hj e
    have := d i hi
    have := d j hj
    apply Nat.succ.inj
    apply u _ _ (by omega) (by omega)
    change r (i+1)=r (j+1)
    unfold s at e
    split at e <;> split at e <;> omega

theorem finiteTest (r : α → Nat) (count : Nat) (b : ∀ x, r x<count)
    (u : ∀ x y, r x=r y → x=y) (good : α → Prop)
    (g : ∀ i<count, good (iterateSource f x i)) (n : Nat) :
    good (iterateSource f x n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases lt : n<count
    · exact g n lt
    apply Classical.byContradiction
    intro bad
    suffices n+1≤count by omega
    have earlier (i j : Nat) (hi : i<j) (hj : j≤n)
        (e : iterateSource f x i=iterateSource f x j) : False := by
      have a := ih (i+(n-j)) (by omega)
      rw [iterateAdd,e,←iterateAdd,Nat.add_sub_of_le hj] at a
      exact bad a
    apply numbers (fun i => r (iterateSource f x i)) _ _ (fun i _ => b _)
    intro i j hi hj e
    have v := u _ _ e
    rcases Nat.lt_trichotomy i j with a|a|a
    · exact False.elim (earlier i j a (by omega) v)
    · exact a
    exact False.elim (earlier j i a (by omega) v.symm)

def code : Word → Nat
  | [] => 0
  | a::w => 1+a.val+3*code w

theorem sizeCode (w : Word) : code w+2≤3^(w.length+1) := by
  induction w with
  | nil => decide
  | cons a w ih =>
    rw [code,List.length_cons,Nat.pow_succ _ (w.length+1)]
    omega

theorem uniqueCode {w v : Word} (e : code w=code v) : w=v := by
  induction w generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons _ _ => rw [code,code] at e;omega
  | cons a w ih =>
    cases v with
    | nil => rw [code,code] at e;omega
    | cons b v =>
      rw [code,code] at e
      have v1 : code w=code v := by rcases Nat.lt_trichotomy (code w) (code v) with h|h|h <;> omega
      have p : a=b := by apply Fin.ext;omega
      rw [p,ih (show code w=code v by omega)]

def rank (x : State) := x.1.val+3*code x.2
def space (m : Nat) := 3*3^(m+1)

theorem sizeRank (x : State) (b : x.2.length≤m) : rank x<space m := by
  have := sizeCode x.2
  have := Nat.pow_le_pow_right (by decide : 0<3) (Nat.add_le_add_right b 1)
  unfold rank space
  omega

theorem uniqueRank (x y : State) (e : rank x=rank y) : x=y := by
  unfold rank at e
  have v1 : code x.2=code y.2 := by rcases Nat.lt_trichotomy (code x.2) (code y.2) with h|h|h <;> omega
  apply Prod.ext
  · apply Fin.ext;omega
  exact uniqueCode (by omega)

variable {T : Table} {s : State}

theorem First.bounded (h : First T s n)
    (v : ∀ i<n, (iterateSource (step T) s i).2.length≤m) : n≤space m := by
  apply numbers (fun i => rank (iterateSource (step T) s i)) _ _ (fun i hi => sizeRank _ (v i hi))
  intro i j hi hj e
  have a := h.before (Nat.le_of_lt hi)
  have b := h.before (Nat.le_of_lt hj)
  rw [uniqueRank _ _ e] at a
  have := a.unique b
  omega

theorem First.keeps (I : State → Prop)
    (v : ∀ x, Clear x.2 → I x → I (step T x))
    (h : First T s n) (g : I s) (i : Nat) (hi : i≤n) :
    I (iterateSource (step T) s i) := by
  induction i generalizing s n with
  | zero => exact g
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [First] at h
      exact ih h.2 (v _ h.1 g) (by omega)

end Rule30.Rotor.Front.Pair.Compass.Triad
