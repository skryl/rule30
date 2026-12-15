import Rule30.CompassBellApertureSevenWellOutput

/-!
One epoch consumes all scans for a raw Rule 30 tick.
The exponent of the binary source clock grows at each epoch.
-/
namespace Rule30.Watched.Control.Seven.Edge.Well
open Tag Token
open Scan (Digit Line)

variable (σ : Scheme)
variable {n x k : Nat} {t : Time}

theorem reset {P : Profile} (σ : Engine P) (k m : Nat) (t : Time) (y : Line) {u : Tape} {ev : Event}
    (h : Via σ ev 1 u 1 (cells m (fun i => copyTo t (y i)))) :
    Journey σ ev
      ((scanner σ).state 1 (cells (Scan.period k) (fun i => ki (Scan.clock i))++[si]++
        u++[ei t 1])) ((scanner σ).state 0 (board k m t y)) := by
  have a := copy σ (Scan.period k) 1 (fun i => ki (Scan.clock i)) (fun i => kc (Scan.clock i))
    (fun i => hold σ 1 (ki (Scan.clock i)) (by simp) rfl)
  have u : (scanner σ).Pass 1 [si] 1 [sc] := hold σ 1 si (by simp) rfl
  have v : (scanner σ).Pass 1 [ei t 1] 0 [ec t] := item σ 1 (ei t 1) (by simp)
  exact ((h.pre (via (a.append u))).post (via v)).run

theorem epoch (r : Nat) (p : Past) (t : Time) (h : Blank n x) (l : 77≤n)
    (q : r+2+n≤2^k) (e : Bool) :
    Journey σ (report t e (updated t x) (n+1))
      ((scanner σ).state 0 (board k (r+2+n) t (line r p t x)))
      ((scanner σ).state 0 (board (k+1) (r+1+2+size t n) (t+1)
        (line (r+1) (firstDigit r p t x) (t+1) (amended σ.gate t e (updated t x))))) := by
  have a := rounds σ q t (line r p t x)
  rw [Blank.endPhase r p t h l q,issued,←Scan.twice] at a
  obtain ⟨d,_,v⟩ := a
  have u := reset σ (k+1) _ _ _ (outputs r p t σ h l e)
  simp only [List.append_assoc] at v u
  exact u.pre ⟨d,v⟩

theorem enough {r : Nat} (l : 77≤n) (h : r+2+n≤2^k) :
    r+1+2+size t n≤2^(k+1) := by
  rw [size,Nat.pow_succ]
  split <;> omega

theorem padded (l : 77≤n) : 77≤size t n := by rw [size];omega

theorem continued (l : 77≤n) (h : Blank n x) (e : Bool) :
    Blank (size t n) (amended σ.gate t e (updated t x)) := by
  intro i u
  rw [size] at u
  rw [amended]
  split
  · rename_i a
    rw [if_pos a] at u
    obtain ⟨j,rfl⟩ : ∃ j,i=75+j := ⟨i-75,by omega⟩
    rw [high,h.step l t j (by omega)]
  rename_i a
  rw [if_neg a] at u
  rw [edit]
  split
  · rw [Nat.testBit_xor,Nat.testBit_two_pow,h.step l t i (by omega)]
    simp [show 73≠i by omega,show i≠73 by omega]
  exact h.step l t i (by omega)

def Ready (age : Nat) (t : Time) (x : Nat) (c : Config σ) :=
  ∃ k r n p, age≤k ∧ 77≤n ∧ r+2+n≤2^k ∧ Blank n x ∧
    c=(scanner σ).state 0 (board k (r+2+n) t (line r p t x))

variable {σ} {a : Config σ} {age : Nat}

def event (t : Time) (e : Bool) (y : Nat) : Event :=
  if probe t then some (y.testBit 73,e) else none

theorem Ready.advance (h : Ready σ age t x a) (e : Bool) :
    ∃ b, Journey σ (event t e (updated t x)) a b ∧
      Ready σ (age+1) (t+1) (amended σ.gate t e (updated t x)) b := by
  obtain ⟨k,r,n,p,d,u,v,w,rfl⟩ := h
  have y := epoch σ r p t w u v e
  simp only [report,show 73<n+1 by omega,true_and] at y
  exact ⟨_,y,k+1,r+1,size t n,_,by omega,padded u,enough u v,continued _ u w _,rfl⟩

end Rule30.Watched.Control.Seven.Edge.Well
