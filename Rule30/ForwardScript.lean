import Rule30.ForwardSelect

/-!
Finite lists of literal commands on the expanding array. Commands
after the end of the list are computed by the preceding transfer.
The installation recursion constructs just the initial row.
-/
namespace Rule30.Twin.Dual.Bank.Gate
open RingScan

variable {x : Tape} {i : Nat} {s : Pair} {c : Bool}

theorem Ready.cycles (e : Ready x i s (command s)) (l : Nat) :
    Ready (passes x (6*(3*l))) (i+70*(3*l)) s (command s) := by
  induction l with
  | zero => exact e
  | succ l ih =>
    have a := ih.transfer.transfer.transfer
    simp only [computed,loop] at a
    rw [show 6*(3*(l+1))=6*(3*l)+6+6+6 by omega,
      show i+70*(3*(l+1))=i+70*(3*l)+70+70+70 by omega,
      passes_add,passes_add,passes_add]
    exact a

def phase (x : Tape) (n : Nat) := passes x (6*slot 0 n)

theorem advance (n : Nat) (e : Ready (phase x n) (base 0 n) s c) :
    Ready (phase x (n+1)) (base 0 (n+1)) (result s c) (command (result s c)) := by
  obtain ⟨l,h⟩ := spacing (35*slot 0 n+55)
  rw [show 2*(35*slot 0 n+55)=cover 0 (slot 0 n) by unfold cover address;omega] at h
  rw [phase,base,slot,h,show 6*(slot 0 n+(1+3*l))=6*slot 0 n+6+6*(3*l) by omega,
    show 110*0+address (slot 0 n+(1+3*l))=base 0 n+70+70*(3*l) by unfold base address;omega,
    passes_add,passes_add]
  exact e.transfer.cycles l

def origin (s : Pair) := put (label s) 40 (stream stockProgram)

def choice (p : List Bool) (n : Nat) (s : Pair) := (p[n]?).getD (command s)

def stateAt (s : Pair) (p : List Bool) : Nat → Pair
  | 0 => s
  | n+1 => result (stateAt s p n) (choice p n (stateAt s p n))

def mode (s : Pair) (p : List Bool) (n : Nat) := choice p n (stateAt s p n)

def overrideAt (x : Tape) (n : Nat) (c : Bool) :=
  steps (replace (phase x n) (base 0 n+14) c) (6*slot 0 n)

def load (s : Pair) (p : List Bool) : Nat → Tape
  | 0 => origin s
  | n+1 => match p[n]? with
    | none => load s p n
    | some b => overrideAt (load s p n) n b

def initialRow (s : Pair) (p : List Bool) := load s p p.length

variable (s : Pair) (p : List Bool)

theorem natural (n : Nat) (a : p.length≤n) : mode s p n=command (stateAt s p n) := by
  rw [mode,choice,List.getElem?_eq_none a]
  rfl

theorem assigned (n : Nat) (a : n<p.length) : mode s p n=p[n] := by
  rw [mode,choice,List.getElem?_eq_getElem a]
  rfl

theorem starts : Ready (origin s) 0 s (command s) := by
  rw [origin]
  refine ⟨fun j h => ?_,?_⟩
  · rw [Nat.zero_add,put,if_pos h,default_header]
  funext j
  rw [Loop.drop,put,if_neg (by omega),show 0+40+j-40=j by omega]

theorem localized (x : Tape) (n j : Nat) (b : Bool)
    (a : j<base 0 n+14 ∨ base 0 n+14+12*slot 0 n<j) :
    overrideAt x n b j=x j := by
  have u : steps (phase x n) (6*slot 0 n)=x := cancel _ _
  conv => rhs;rw [← u]
  exact local_steps _ _ (fun k _ _ => by rw [replace,if_neg (by omega)])

theorem issue (n : Nat)
    (u : Ready (phase (load s p n) n) (base 0 n) (stateAt s p n)
      (command (stateAt s p n))) :
    Ready (phase (load s p (n+1)) n) (base 0 n) (stateAt s p n) (mode s p n) := by
  rw [load,mode,choice]
  cases p[n]? with
  | none => exact u
  | some b =>
    simp only [overrideAt,phase,reverse_cancel]
    exact u.recode b

theorem launch (n : Nat) :
    Ready (phase (load s p n) n) (base 0 n) (stateAt s p n)
      (command (stateAt s p n)) := by
  induction n with
  | zero => exact starts _
  | succ n ih => exact advance n (issue s p n ih)

theorem launched (n : Nat) :
    Ready (phase (load s p (n+1)) n) (base 0 n) (stateAt s p n) (mode s p n) :=
  issue s p n (launch s p n)

theorem finite (n : Nat) (a : p.length≤n) : load s p n=initialRow s p := by
  induction a with
  | refl => rfl
  | @step k h ih =>
    rw [load,List.getElem?_eq_none h]
    exact ih

theorem agrees {n m j : Nat} (a : n≤m) (b : j<base 0 n+14) :
    load s p m j=load s p n j := by
  induction a with
  | refl => rfl
  | @step k a ih =>
    have t := ordered 0 a
    rw [load]
    cases p[k]? with
    | none => exact ih
    | some z =>
      exact (localized _ _ _ _ (.inl (by unfold base address at *;omega))).trans ih

theorem installed (n j : Nat) (a : j<base 0 (n+1)+14) :
    initialRow s p j=load s p (n+1) j := by
  by_cases b : p.length≤n+1
  · rw [finite _ _ _ b]
  exact agrees s p (by omega) a

def limit (n : Nat) := base 0 (n-1)+40+12*slot 0 (n-1)

theorem cutoff (j : Nat) (a : limit p.length≤j) : initialRow s p j=wallpaper j := by
  have u (n : Nat) (h : n≤p.length) : load s p n j=wallpaper j := by
    induction n with
    | zero =>
      have t : 40≤j := by unfold limit at *;omega
      rw [load,origin,wallpaper,input,put,put,if_neg (by omega),if_neg (by omega)]
    | succ n ih =>
      have t := ordered 0 (show n≤p.length-1 by omega)
      rw [load]
      cases p[n]? with
      | none => exact ih (by omega)
      | some z =>
        exact (localized _ _ _ _ (.inr (by unfold limit base address at *;omega))).trans (ih (by omega))
  exact u _ (Nat.le_refl _)

end Rule30.Twin.Dual.Bank.Gate
