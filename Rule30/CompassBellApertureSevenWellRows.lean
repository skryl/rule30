import Rule30.CompassBellApertureSevenWellChip

namespace Rule30.Watched.Control.Seven.Edge.Well
open Tag Token
open Scan (Digit Line accum carry final binary bit tag recover)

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

variable {P : Profile} (σ : Engine P)

theorem scan (n : Nat) (q : Nat → Phase) (a b : Nat → Tape)
    (h : ∀ i<n,(scanner σ).Pass (q i) (a i) (q (i+1)) (b i)) :
    (scanner σ).Pass (q 0) (parts n a) (q n) (parts n b) := by
  induction n with
  | zero => exact (scanner σ).empty _
  | succ n ih =>
    rw [more,more]
    exact (ih (fun i l => h i (by omega))).append (h n (by omega))

theorem copy (n : Nat) (q : Phase) (a b : Nat → Token)
    (h : ∀ i, (scanner σ).Pass q [a i] q [b i]) : (scanner σ).Pass q (cells n a) q (cells n b) :=
  scan σ n (fun _ => q) (fun i => [a i]) (fun i => [b i]) (fun i _ => h i)

theorem collect (n : Nat) (x : Line) :
    (scanner σ).Pass 0 (cells n (fun i => kc (x i))) (Scan.phase (accum x n))
      (cells n (fun i => kd (Scan.P x i))) := by
  apply scan σ n (fun i => Scan.phase (accum x i)) (fun i => [kc (x i)]) (fun i => [kd (Scan.P x i)])
  intro i _
  have e := item σ (Scan.phase (accum x i)) (kc (x i)) (by simp)
  have j (z : Digit) : Scan.half (Scan.phase z)=z :=
    (show ∀ u : Digit, Scan.half (Scan.phase u)=u by decide) z
  change (scanner σ).Pass _ _ (Scan.phase (accum x i)+Scan.phase (x i))
    [kd (Scan.half (Scan.phase (accum x i))+x i)] at e
  rw [j,Scan.sum,Scan.plus,Scan.sum] at e
  exact e

theorem double (n : Nat) :
    parts n (fun _ => [ki 2,ki 0])=cells (2*n) (fun i => ki (Scan.clock i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [more,ih,Nat.mul_succ,longer,longer]
    simp [List.append_assoc,Scan.alternates,show 2*n%2=0 by omega,show (2*n+1)%2≠0 by omega]

theorem keep (n : Nat) (x : Line) :
    (scanner σ).Pass 0 (cells n (fun i => kd (x i))) 0 (cells n (fun i => ki (x i))) :=
  copy σ _ _ _ _ (fun i => item σ 0 (kd (x i)) (by simp))

theorem grow (n : Nat) (x : Line) :
    (scanner σ).Pass 4 (cells n (fun i => kd (x i))) 4 (cells (2*n) (fun i => ki (Scan.clock i))) := by
  rw [←double]
  exact scan σ n (fun _ => 4) (fun i => [kd (x i)]) (fun _ => [ki 2,ki 0])
    (fun i _ => item σ 4 (kd (x i)) (by simp))

def first (n m : Nat) (t : Time) (u x y : Line) :=
  cells n (fun i => kc (u i)) ++ [sc] ++ cells m (fun i => dc t (x i) (y i)) ++ [ec t]

def second (n m : Nat) (t : Time) (u x y : Line) (b : Bool) :=
  cells n (fun i => kd (u i)) ++ [sd b] ++ cells m (fun i => dd t (x i) (y i)) ++ [ed t]

def third (n m : Nat) (t : Time) (u x y : Line) (p : Phase) :=
  cells n (fun i => ki (u i)) ++ [si] ++ cells m (fun i => di t (x i) (y i)) ++ [ei t p]

theorem hold (p : Phase) (a : Token) (e : a≠ticket true) (z : offset a=0) :
    (scanner σ).Pass p [a] p (emit σ p a) := by
  have b := item σ p a e
  rw [z,Fin.add_zero] at b
  exact b

theorem clockPass {n : Nat} {u : Line} {b : Bool} (h : Scan.phase (accum u n)=Scan.mode b)
    (m : Nat) (t : Time) (x y : Line) :
    (scanner σ).Pass 0 (first n m t u x y) (Scan.mode b) (second n m t (Scan.P u) x y b) := by
  have a := collect σ n u
  rw [h] at a
  have c : (scanner σ).Pass (Scan.mode b) [sc] (Scan.mode b) [sd b] := by
    cases b <;> exact item σ _ sc (by simp)
  have d := copy σ m (Scan.mode b) (fun i => dc t (x i) (y i)) (fun i => dd t (x i) (y i))
    (fun i => hold σ (Scan.mode b) (dc t (x i) (y i)) (by simp) rfl)
  exact ((a.append c).append d).append (hold σ (Scan.mode b) (ec t) (by simp) rfl)

theorem again (n m : Nat) (t : Time) (u x y : Line) (p : Phase) :
    (scanner σ).Pass p (third n m t u x y p) 0 (first n m t u x y) := by
  have a := copy σ n p (fun i => ki (u i)) (fun i => kc (u i))
    (fun i => hold σ p (ki (u i)) (by simp) rfl)
  have d := copy σ m p (fun i => di t (x i) (y i)) (fun i => dc t (x i) (y i))
    (fun i => hold σ p (di t (x i) (y i)) (by simp) rfl)
  have b := item σ p (ei t p) (by simp)
  change (scanner σ).Pass p [ei t p] (p+(0-p)) [ec t] at b
  rw [(show ∀ r : Phase,r+(0-r)=0 by decide) p] at b
  exact ((a.append (hold σ p si (by simp) rfl)).append d).append b

end Rule30.Watched.Control.Seven.Edge.Well
