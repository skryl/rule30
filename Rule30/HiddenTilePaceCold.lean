import Rule30.HiddenTilePace

/-!
Three periods at a moving seam. Each cold piece passes the idle
clock with a phase offset, so the next piece remains cold. The sum
of the travel time and the offset is a multiple of 17.
-/
namespace Rule30.HiddenTile.Pace
open Ruler (frame)
open Piece

def width : List Piece → Nat
  | [] => 0
  | b::bs => span b+width bs

def ticks : List Piece → Nat
  | [] => 0
  | b::bs => cost b+ticks bs

def offset : List Piece → Nat
  | [] => 0
  | b::bs => phase b+offset bs

def Cold (x : Row) (j : Int) (p : Nat) : List Piece → Prop
  | [] => True
  | b::bs => Strip x (j-↑(span b)) (span b) (body b p) ∧
      Cold x (j-↑(span b)) (p+phase b) bs

theorem reset (b : Piece) : (phase b+cost b)%17=0 := by cases b <;> decide

theorem cycle (b : Piece) : ∀ p : Fin 17,
    body b p.val<2^(span b) ∧ body b p.val%4=clock false (p.val+phase b)%4 ∧
    tick (2^(span b)*(clock false p.val%4)+body b p.val)%2^(span b)=body b (p.val+1) := by
  cases b <;> decide +kernel

theorem parts (b : Piece) (p : Nat) :
    body b p<2^(span b) ∧ body b p%4=clock false (p+phase b)%4 ∧
    tick (2^(span b)*(clock false p%4)+body b p)%2^(span b)=body b (p+1) := by
  have h := cycle b ⟨p%17,by omega⟩
  dsimp only [body,clock] at h ⊢
  rw [Nat.mod_mod,show (p%17+phase b)%17=(p+phase b)%17 by omega,
    show (p%17+1)%17=(p+1)%17 by omega] at h
  exact h

theorem join {x : Row} {j : Int} {l k u v : Nat}
    (f : Strip x (j-↑l) l u) (g : Strip x j k v) (small : u<2^l) :
    Strip x (j-↑l) (l+k) (2^l*v+u) := by
  intro i hi
  rw [Nat.testBit_two_pow_mul_add _ small]
  split
  · exact f i (by omega)
  rw [show j-↑l+↑i=j+↑(i-l) by omega]
  exact g _ (by omega)

theorem piecePair {x : Row} {j : Int} {b : Piece} {p : Nat}
    (h : Strip x j (span b) (body b p)) :
    Strip x j 2 (clock false (p+phase b)%4) :=
  h.trim (by cases b <;> decide) (parts b p).2.1

theorem Cold.next {x : Row} {t p : Nat} {j : Int} {bs : List Piece}
    (h : Cold (frame x t) j p bs)
    (pair : Strip (frame x t) j 2 (clock false p%4)) :
    Cold (frame x (t+1)) j (p+1) bs := by
  induction bs generalizing j p with
  | nil => trivial
  | cons b bs ih =>
    rw [Cold] at h ⊢
    constructor
    · have z := join h.1 pair (parts b p).1
      exact z.next.trim (by omega) (parts b p).2.2
    rw [show p+1+phase b=p+phase b+1 by omega]
    exact ih h.2 (piecePair h.1)

theorem Cold.phase_eq {x : Row} {p q : Nat} {j : Int} {bs : List Piece}
    (h : Cold x j p bs) (e : p%17=q%17) : Cold x j q bs := by
  induction bs generalizing j p q with
  | nil => trivial
  | cons b bs ih =>
    rw [Cold] at h ⊢
    rw [body,←e]
    exact ⟨h.1,ih h.2 (by omega)⟩

theorem Cold.bottom {x : Row} {j : Int} {p : Nat} {bs : List Piece}
    (h : Cold x j p bs) (g : Strip x j 2 (clock false p%4)) :
    x (j-↑(width bs))=lane false (p+offset bs) 0 := by
  induction bs generalizing j p with
  | nil =>
    have z := g 0 (by decide)
    rw [width,offset,Nat.add_zero,Int.natCast_zero,Int.sub_zero]
    rw [Int.natCast_zero,Int.add_zero,show (4:Nat)=2^2 by decide,Nat.testBit_mod_two_pow] at z
    exact z
  | cons b bs ih =>
    rw [Cold] at h
    rw [width,offset,←Nat.add_assoc,show j-↑(span b+width bs)=j-↑(span b)-↑(width bs) by omega]
    exact ih h.2 (piecePair h.1)

end Rule30.HiddenTile.Pace
