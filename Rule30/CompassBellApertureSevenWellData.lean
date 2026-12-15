import Rule30.CompassBellApertureSevenWellRows

namespace Rule30.Watched.Control.Seven.Edge.Well
open Tag Token
open Scan (Digit Line accum carry final binary bit tag recover)

variable {P : Profile} (σ : Engine P)

def ProgressBy (p : Phase) (x : Tape) (q : Phase) (y : Tape) :=
  ∃ n : Nat, 0<n ∧ (scanner σ).Clear ((scanner σ).state p x) n ((scanner σ).state q y)

variable {σ} {p q r : Phase} {a b c : Tape}

theorem ProgressBy.trans (h : ProgressBy σ p a q b) (g : ProgressBy σ q b r c) : ProgressBy σ p a r c := by
  obtain ⟨n,l,i⟩ := h
  obtain ⟨m,k,j⟩ := g
  exact ⟨n+m,by omega,i.add j⟩

variable (σ)

theorem progress (h : (scanner σ).Pass p a q b) (v : 0<a.length) : ProgressBy σ p a q b := by
  obtain ⟨n,l,e⟩ := h.run
  exact ⟨n,by omega,e⟩

def response (last : Bool) (t : Time) (x y z : Digit) :=
  if last then finish σ t x y z else [di t x z]

theorem data (last : Bool) (t : Time) (x y : Line) (m : Nat) :
    (scanner σ).Pass (carry last 0) (cells m (fun i => dd t (x i) (y i)))
      (carry last (accum y m))
      (parts m (fun i => response σ last t (x i) (y i) (Scan.P y i))) := by
  apply scan σ m (fun i => carry last (accum y i)) (fun i => [dd t (x i) (y i)])
    (fun i => response σ last t (x i) (y i) (Scan.P y i))
  intro i _
  have a := item σ (carry last (accum y i)) (dd t (x i) (y i)) (by simp)
  rw [show offset (dd t (x i) (y i))=Scan.phase (y i) by rfl,Scan.advance,Scan.sum,emit,(recover _ _).1,Scan.sum] at a
  simp only [(recover _ _).2] at a
  exact a

theorem continueScan (n m : Nat) (t : Time) (u x y : Line) :
    (scanner σ).Pass 0 (second n m t u x y false) (carry false (accum y m))
      (third n m t u x (Scan.P y) (carry false (accum y m))) := by
  have a := (keep σ n u).append (item σ 0 (sd false) (by simp))
  have e := hold σ (carry false (accum y m)) (ed t) (by simp) rfl
  rw [emit,(recover _ _).2,if_neg (by decide)] at e
  exact (a.append (data σ false t x y m)).append e

def result (t : Time) (x : Line) (i : Nat) :=
  P.emitCell σ.gate t (Scan.lag x 2 i) (Scan.lag x 1 i) (x i)

theorem evaluated {m k : Nat} (bound : m≤2^k) (t : Time) (x : Line) :
    let y := Scan.power Scan.P x (Scan.period k-2)
    (scanner σ).Pass 1 (cells m (fun i => dd t (x i) (y i))) (carry true (accum y m))
      (parts m (result σ t x)) := by
  let y := Scan.power Scan.P x (Scan.period k-2)
  have a := data σ true t x y m
  have e : parts m (fun i => response σ true t (x i) (y i) (Scan.P y i))=parts m (result σ t x) := by
    apply congr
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
    dsimp only [response,if_true,finish]
    rw [e₁,e₂]
    rfl
  rw [e] at a
  exact a

def issued (n m : Nat) (t : Time) (x : Line) (p : Phase) :=
  cells (2*n) (fun i => ki (Scan.clock i)) ++ [si] ++ parts m (result σ t x) ++
    (blanks (P.advance t) ++ [ei (P.advance t) p])

theorem issueScan {m k : Nat} (bound : m≤2^k) (t : Time) (u x : Line) :
    let y := Scan.power Scan.P x (Scan.period k-2)
    (scanner σ).Pass 4 (second (Scan.period k) m t u x y true) (carry true (accum y m))
      (issued σ (Scan.period k) m t x (carry true (accum y m))) := by
  have a := (grow σ (Scan.period k) u).append (item σ 4 (sd true) (by simp))
  have e := hold σ (carry true (accum (Scan.power Scan.P x (Scan.period k-2)) m)) (ed t) (by simp) rfl
  rw [emit,(recover _ _).2,if_pos rfl] at e
  exact (a.append (evaluated σ bound t x)).append e

end Rule30.Watched.Control.Seven.Edge.Well
