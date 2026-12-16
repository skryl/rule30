import Rule30.CopperCodaFront

/-! A recurring three-state rotation of the stationary pins suffices. Any matching western prefix and arbitrary eastern data are permitted. -/
namespace Rule30.Copper.Coda
open DoubleRelay.Bobbin
open MovingReel
open CyclicScan hiding first
open HiddenTile.Ivy.Fifo (Word)
open Carillon (Stream Token)
open Ruler (frame)


set_option Elab.async false

open Carillon (pair token result translated recover)
open Carillon.Token

def spin : Token → Token
  | first => second
  | second => clear
  | _ => first

def trit : Token → Nat
  | first => 0
  | second => 1
  | _ => 2

theorem rolled (r : Token) : trit (spin r)=(trit r+1)%3 := by cases r <;> decide

theorem residue (j : Nat) : 2^j%3≠0 := by
  induction j with
  | zero => decide
  | succ j ih => rw [Nat.pow_succ];omega

theorem mismatch {x y : Row} {r s : Token} (a : (datum (pair r)).placed x)
    (b : (datum (pair s)).placed y) (u : trit r ≠ trit s) :
    ∃i : Int,0≤i ∧ i≤2 ∧ x i≠y i := by
  obtain ⟨x0,x1,x2⟩ := Register.cells a
  obtain ⟨y0,y1,y2⟩ := Register.cells b
  by_cases l : x 0=y 0
  · by_cases m : x 1=y 1
    · by_cases n : x 2=y 2
      · rw [x0,y0] at l
        rw [x1,y1] at m
        rw [x2,y2] at n
        have e : datum (pair r)=datum (pair s) := by
          exact Register.mk.injEq .. |>.mpr ⟨Bool.not_inj n,Bool.not_inj m,l⟩
        have t : r=s := by rw [←recover r,←recover s,e]
        exact False.elim (u (congrArg _ t))
      exact ⟨2,by decide,by decide,n⟩
    exact ⟨1,by decide,by decide,m⟩
  exact ⟨0,by decide,by decide,l⟩

variable {x : Row} {p : Program} {n b : Nat}

theorem supplyEq (h : Cyclic p n b) (k : Nat) : supply p (n+b*k)=supply p n := by
  have g (i : Nat) (e : n≤i) : Cyclic p i b := ⟨h.1,fun j u => h.2 j (by omega)⟩
  induction k with
  | zero => rw [Nat.mul_zero,Nat.add_zero]
  | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,(g _ (by omega)).same,ih]

theorem rotating (h : Cyclic p n b) (f : Nat → Token)
    (a : ∀i,Station (run x (period*n+period*b*i)) p (n+b*i) (datum (pair (f i))))
    (e : ∀i,trit (f (i+1))=(trit (f i)+1)%3) :
    Drift x (period*n) (period*b) := by
  have z (i : Nat) : trit (f i)%3=(trit (f 0)+i)%3 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [e];omega
  have w (i : Nat) := a i
  simp only [run_add] at w
  constructor
  intro j
  constructor
  · have v := Nat.mul_pos h.1 (Nat.two_pow_pos j)
    rw [Nat.mul_assoc,period]
    omega
  · intro i l
    have u := w 0
    rw [Nat.mul_zero,Nat.mul_zero,Nat.add_zero,run] at u
    rw [(w (2^j)).1 _ l,u.1 _ l,supplyEq h]
  rw [←Nat.mul_add]
  apply mismatch (w _).2 (w _).2
  have := z (2^j+2^j)
  have := z (2^j)
  have := residue j
  omega

end Rule30.Copper.Coda
