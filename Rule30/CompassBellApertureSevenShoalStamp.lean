import Rule30.CompassBellApertureSevenWellFresh

namespace Rule30.Watched.Control.Seven.Edge.Shoal
open Well
open Tag Well.Token
open Scan (Digit Line accum carry final binary bit tag recover)

/-!
One timestamp per data token. All clock and data scans transport
these labels unchanged until the final local pass. The end marker
carries label 28. The underlying binary table is unchanged.
-/
abbrev Stamp := Nat → Time

variable {P : Profile} (σ : Engine P)

def first (n m : Nat) (t : Stamp) (u x y : Line) :=
  cells n (fun i => kc (u i)) ++ [sc] ++ cells m (fun i => dc (t i) (x i) (y i)) ++ [ec 28]

def second (n m : Nat) (t : Stamp) (u x y : Line) (b : Bool) :=
  cells n (fun i => kd (u i)) ++ [sd b] ++ cells m (fun i => dd (t i) (x i) (y i)) ++ [ed 28]

def third (n m : Nat) (t : Stamp) (u x y : Line) (p : Phase) :=
  cells n (fun i => ki (u i)) ++ [si] ++ cells m (fun i => di (t i) (x i) (y i)) ++ [ei 28 p]

theorem hold (p : Phase) (a : Token) (e : a≠ticket true) (z : offset a=0) :
    (scanner σ).Pass p [a] p (emit σ p a) := by
  have b := item σ p a e
  rw [z,Fin.add_zero] at b
  exact b

theorem clockPass {n : Nat} {u : Line} {b : Bool} (h : Scan.phase (accum u n)=Scan.mode b)
    (m : Nat) (t : Stamp) (x y : Line) :
    (scanner σ).Pass 0 (first n m t u x y) (Scan.mode b) (second n m t (Scan.P u) x y b) := by
  have a := collect σ n u
  rw [h] at a
  have c : (scanner σ).Pass (Scan.mode b) [sc] (Scan.mode b) [sd b] := by
    cases b <;> exact item σ _ sc (by simp)
  have d := Well.copy σ m (Scan.mode b) (fun i => dc (t i) (x i) (y i)) (fun i => dd (t i) (x i) (y i))
    (fun i => hold σ (Scan.mode b) (dc (t i) (x i) (y i)) (by simp) rfl)
  exact ((a.append c).append d).append (hold σ (Scan.mode b) (ec 28) (by simp) rfl)

theorem again (n m : Nat) (t : Stamp) (u x y : Line) (p : Phase) :
    (scanner σ).Pass p (third n m t u x y p) 0 (first n m t u x y) := by
  have a := Well.copy σ n p (fun i => ki (u i)) (fun i => kc (u i))
    (fun i => hold σ p (ki (u i)) (by simp) rfl)
  have d := Well.copy σ m p (fun i => di (t i) (x i) (y i)) (fun i => dc (t i) (x i) (y i))
    (fun i => hold σ p (di (t i) (x i) (y i)) (by simp) rfl)
  have b := item σ p (ei 28 p) (by simp)
  change (scanner σ).Pass p [ei 28 p] (p+(0-p)) [ec 28] at b
  rw [(show ∀ r : Phase,r+(0-r)=0 by decide) p] at b
  exact ((a.append (hold σ p si (by simp) rfl)).append d).append b

theorem data (last : Bool) (t : Stamp) (x y : Line) (m : Nat) :
    (scanner σ).Pass (carry last 0) (cells m (fun i => dd (t i) (x i) (y i)))
      (carry last (accum y m))
      (parts m (fun i => response σ last (t i) (x i) (y i) (Scan.P y i))) := by
  apply scan σ m (fun i => carry last (accum y i)) (fun i => [dd (t i) (x i) (y i)])
    (fun i => response σ last (t i) (x i) (y i) (Scan.P y i))
  intro i _
  have a := item σ (carry last (accum y i)) (dd (t i) (x i) (y i)) (by simp)
  rw [show offset (dd (t i) (x i) (y i))=Scan.phase (y i) by rfl,Scan.advance,Scan.sum,emit,(recover _ _).1,Scan.sum] at a
  simp only [(recover _ _).2] at a
  exact a

theorem continueScan (n m : Nat) (t : Stamp) (u x y : Line) :
    (scanner σ).Pass 0 (second n m t u x y false) (carry false (accum y m))
      (third n m t u x (Scan.P y) (carry false (accum y m))) := by
  have a := (keep σ n u).append (item σ 0 (sd false) (by simp))
  have e := hold σ (carry false (accum y m)) (ed 28) (by simp) rfl
  rw [emit,(recover _ _).2,if_neg (by decide)] at e
  exact (a.append (data σ false t x y m)).append e

def result (t : Stamp) (x : Line) (i : Nat) :=
  P.emitCell σ.gate (t i) (Scan.lag x 2 i) (Scan.lag x 1 i) (x i)

theorem evaluated {m k : Nat} (bound : m≤2^k) (t : Stamp) (x : Line) :
    let y := Scan.power Scan.P x (Scan.period k-2)
    (scanner σ).Pass 1 (cells m (fun i => dd (t i) (x i) (y i))) (carry true (accum y m))
      (parts m (result σ t x)) := by
  let y := Scan.power Scan.P x (Scan.period k-2)
  have a := data σ true t x y m
  have e : parts m (fun i => response σ true (t i) (x i) (y i) (Scan.P y i))=parts m (result σ t x) := by
    apply Well.congr
    intro i l
    obtain ⟨p,q⟩ := Scan.decode x (k:=k) (i:=i) (by omega)
    rw [show Scan.period k-1=Scan.period k-2+1 by have := Scan.positive k;omega,Scan.power] at p
    have e₁ : x i-Scan.P y i=Scan.lag x 1 i := by
      change x i-Scan.P (Scan.power Scan.P x (Scan.period k-2)) i=_
      rw [p,Scan.D]
      exact (show ∀ a b : Digit,a-(a-b)=b by decide) _ _
    have e₂ : x i-2*Scan.P y i+y i=Scan.lag x 2 i := by
      unfold y
      rw [p,q,Scan.difference,Scan.D]
      exact (show ∀ a b c : Digit,a-2*(a-b)+(a-b-b+c)=c by decide +kernel) _ _ _
    dsimp only [response,if_true,Well.finish]
    rw [e₁,e₂]
    rfl
  rw [e] at a
  exact a

def issued (n m : Nat) (t : Stamp) (x : Line) (p : Phase) :=
  cells (2*n) (fun i => ki (Scan.clock i)) ++ [si] ++ parts m (result σ t x) ++
    (blanks (P.advance 28) ++ [ei (P.advance 28) p])

theorem issueScan {m k : Nat} (bound : m≤2^k) (t : Stamp) (u x : Line) :
    let y := Scan.power Scan.P x (Scan.period k-2)
    (scanner σ).Pass 4 (second (Scan.period k) m t u x y true) (carry true (accum y m))
      (issued σ (Scan.period k) m t x (carry true (accum y m))) := by
  have a := (grow σ (Scan.period k) u).append (item σ 4 (sd true) (by simp))
  have e := hold σ (carry true (accum (Scan.power Scan.P x (Scan.period k-2)) m)) (ed 28) (by simp) rfl
  rw [emit,(recover _ _).2,if_pos rfl] at e
  exact (a.append (evaluated σ bound t x)).append e

end Rule30.Watched.Control.Seven.Edge.Shoal
