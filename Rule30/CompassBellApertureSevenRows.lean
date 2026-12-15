import Rule30.CompassBellApertureSevenChip

/-!
The scanner reads the old word exactly once per pass. These lemmas
cover clock generation, clock doubling, reading data into the next
pass, and the final phase reset.
-/
namespace Rule30.Watched.Control.Seven.Scan
open Tag Token

abbrev Tape := List Token

def parts (n : Nat) (a : Nat → Tape) := (List.range n).flatMap a
def cells (n : Nat) (a : Nat → Token) := parts n (fun i => [a i])

theorem more (n : Nat) (a : Nat → Tape) :
    parts (n+1) a=parts n a++a n := by simp [parts,List.range_succ]

theorem longer (n : Nat) (a : Nat → Token) :
    cells (n+1) a=cells n a++[a n] := more _ _

theorem congr {n : Nat} {a b : Nat → Tape} (h : ∀ i<n,a i=b i) :
    parts n a=parts n b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [more,more,h n (by omega),ih (fun i l => h i (by omega))]

theorem expand {n i : Nat} {a : Nat → Tape} (h : i<n) :
    ∃ l r, parts n a=l++a i++r := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : i=n
    · exact ⟨parts n a,[],by rw [e,more,List.append_nil]⟩
    obtain ⟨l,r,z⟩ := ih (by omega)
    exact ⟨l,r++a n,by rw [more,z,List.append_assoc]⟩

theorem scan (n : Nat) (q : Nat → Phase) (a b : Nat → Tape)
    (h : ∀ i<n,chip.Pass (q i) (a i) (q (i+1)) (b i)) :
    chip.Pass (q 0) (parts n a) (q n) (parts n b) := by
  induction n with
  | zero => exact chip.empty _
  | succ n ih =>
    rw [more,more]
    exact (ih (fun i l => h i (by omega))).append (h n (by omega))

theorem copy (n : Nat) (q : Phase) (a b : Nat → Token)
    (h : ∀ i, chip.Pass q [a i] q [b i]) : chip.Pass q (cells n a) q (cells n b) :=
  scan n (fun _ => q) (fun i => [a i]) (fun i => [b i]) (fun i _ => h i)

def accum (x : Line) : Line
  | 0 => 0
  | n+1 => P x n

theorem sum (x : Line) (i : Nat) : accum x i+x i=P x i := by
  cases i
  · exact Fin.zero_add _
  rfl

theorem collect (n : Nat) (x : Line) :
    chip.Pass 0 (cells n (fun i => kc (x i))) (phase (accum x n))
      (cells n (fun i => kd (P x i))) := by
  apply scan n (fun i => phase (accum x i)) (fun i => [kc (x i)]) (fun i => [kd (P x i)])
  intro i _
  have e := item (phase (accum x i)) (kc (x i)) (by simp)
  have j (z : Digit) : half (phase z)=z :=
    (show ∀ u : Digit, half (phase u)=u by decide) z
  rw [emit,j,sum,offset,plus,sum] at e
  exact e

theorem double (n : Nat) :
    parts n (fun _ => [ki 2,ki 0])=cells (2*n) (fun i => ki (clock i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [more,ih,Nat.mul_succ,longer,longer]
    simp [List.append_assoc,alternates,show 2*n%2=0 by omega,show (2*n+1)%2≠0 by omega]

theorem keep (n : Nat) (x : Line) :
    chip.Pass 0 (cells n (fun i => kd (x i))) 0 (cells n (fun i => ki (x i))) :=
  copy _ _ _ _ (fun i => item 0 (kd (x i)) (by simp))

theorem grow (n : Nat) (x : Line) :
    chip.Pass 4 (cells n (fun i => kd (x i))) 4 (cells (2*n) (fun i => ki (clock i))) := by
  rw [←double]
  exact scan n (fun _ => 4) (fun i => [kd (x i)]) (fun _ => [ki 2,ki 0])
    (fun i _ => item 4 (kd (x i)) (by simp))

def first (n m : Nat) (t : Time) (u x y : Line) :=
  cells n (fun i => kc (u i)) ++ [sc] ++ cells m (fun i => dc t (x i) (y i)) ++ [ec t]

def second (n m : Nat) (t : Time) (u x y : Line) (b : Bool) :=
  cells n (fun i => kd (u i)) ++ [sd b] ++ cells m (fun i => dd t (x i) (y i)) ++ [ed t]

def third (n m : Nat) (t : Time) (u x y : Line) (p : Phase) :=
  cells n (fun i => ki (u i)) ++ [si] ++ cells m (fun i => di t (x i) (y i)) ++ [ei t p]

def mode (b : Bool) : Phase := if b then 4 else 0

theorem hold (p : Phase) (a : Token) (e : a≠flag) (z : offset a=0) :
    chip.Pass p [a] p (emit p a) := by
  have b := item p a e
  rw [z,Fin.add_zero] at b
  exact b

theorem clockPass {n : Nat} {u : Line} {b : Bool} (h : phase (accum u n)=mode b)
    (m : Nat) (t : Time) (x y : Line) :
    chip.Pass 0 (first n m t u x y) (mode b) (second n m t (P u) x y b) := by
  have a := collect n u
  rw [h] at a
  have c : chip.Pass (mode b) [sc] (mode b) [sd b] := by
    cases b <;> exact item _ sc (by simp)
  have d := copy m (mode b) (fun i => dc t (x i) (y i)) (fun i => dd t (x i) (y i))
    (fun i => hold (mode b) (dc t (x i) (y i)) (by simp) rfl)
  exact ((a.append c).append d).append (hold (mode b) (ec t) (by simp) rfl)

theorem again (n m : Nat) (t : Time) (u x y : Line) (p : Phase) :
    chip.Pass p (third n m t u x y p) 0 (first n m t u x y) := by
  have a := copy n p (fun i => ki (u i)) (fun i => kc (u i))
    (fun i => hold p (ki (u i)) (by simp) rfl)
  have d := copy m p (fun i => di t (x i) (y i)) (fun i => dc t (x i) (y i))
    (fun i => hold p (di t (x i) (y i)) (by simp) rfl)
  have b := item p (ei t p) (by simp)
  rw [offset,(show ∀ r : Phase,r+(0-r)=0 by decide) p] at b
  exact ((a.append (hold p si (by simp) rfl)).append d).append b

end Rule30.Watched.Control.Seven.Scan
