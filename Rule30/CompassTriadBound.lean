import Rule30.CompassTriadTrace

/-!
An exhaustive case split for arbitrary production lengths, words
and phase increments. The bound depends only on the initial number
of tokens, with no restriction on any rule.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Triad

variable {T : Table} {x : State} {n : Nat}

theorem cutoff (h : First T x n) : n≤fuel x.2.length := by
  have u : Active 0 1 := by unfold Active;decide
  have w := flip u
  have large := plenty x.2.length
  by_cases a : T.rule 0=[]
  · exact deleting u a h
  by_cases b : T.rule 1=[]
  · exact deleting w b h
  by_cases i : T.move 0=0
  · by_cases j : T.move 1=0
    · have := fixed u i j h
      omega
    have := moving w j i b h
    omega
  by_cases j : T.move 1=0
  · have := moving u i j a h
    omega
  by_cases c : Mixed (T.rule 0)
  · have := mixture u c j b h
    omega
  by_cases d : Mixed (T.rule 1)
  · have := mixture w d i a h
    omega
  have l : Lively T := by
    intro k hk
    rcases choose _ _ _ u hk with rfl|rfl
    · exact ⟨i,a⟩
    exact ⟨j,b⟩
  obtain ⟨m,r,g⟩ := plain c
  obtain ⟨k,s,f⟩ := plain d
  by_cases lo : 7≤n
  · have t := little l g f h lo
    exact small u t.1 t.2 h
  omega

def marked (x : State) := (2:P)∈x.2

def ask (T : Table) : State → Nat → Bool
  | x, 0 => x.2.contains 2
  | x, n+1 => x.2.contains 2 || ask T (step T x) n

def decideMark (T : Table) (x : State) := ask T x (fuel x.2.length)

theorem yes (h : First T x n) {m : Nat} (k : n≤m) : ask T x m=true := by
  induction n generalizing m x with
  | zero =>
    rw [First] at h
    cases m <;> simp [ask,h]
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [First] at h
      rw [ask,Bool.or_eq_true]
      exact .inr (ih h.2 (by omega))

theorem when (h : ask T x n=true) :
    ∃ m≤n, marked (iterateSource (step T) x m) := by
  induction n generalizing x with
  | zero =>
    simp [ask] at h
    exact ⟨0,Nat.le_refl _,h⟩
  | succ n ih =>
    simp [ask] at h
    rcases h with h|h
    · exact ⟨0,Nat.zero_le _,h⟩
    obtain ⟨m,k,g⟩ := ih h
    exact ⟨m+1,by omega,g⟩

theorem earliest (h : marked (iterateSource (step T) x n)) : ∃ m, First T x m := by
  induction n generalizing x with
  | zero => exact ⟨0,h⟩
  | succ n ih =>
    by_cases g : Clear x.2
    · obtain ⟨m,f⟩ := ih (x:=step T x) h
      exact ⟨m+1,g,f⟩
    exact ⟨0,Classical.byContradiction g⟩

theorem correct (T : Table) (x : State) :
    decideMark T x=true ↔ Halts (step T) marked x := by
  constructor
  · intro g
    obtain ⟨m,_,f⟩ := when g
    exact ⟨m,f⟩
  rintro ⟨n,h⟩
  obtain ⟨m,f⟩ := earliest h
  exact yes f (cutoff f)

end Rule30.Rotor.Front.Pair.Compass.Triad
