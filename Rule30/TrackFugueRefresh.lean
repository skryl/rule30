import Rule30.TrackFugueRails
import Rule30.Front

/-! Local intervention certificate. We change exactly one contact
in one row, never in the ordinary run. Through twelve ticks a
1,840-cell window certifies its first 1,816 translated cells.
The remaining 24 are strictly east of the perturbation, so the
actual periodic background supplies them for the next proof step. -/
namespace Rule30.TrackFugue
open HiddenTile.Ivy.Fifo (Word)
open Packet (Has evolve)
open Plan.Packed (join)
set_option Elab.async false

def alter (x : Row) (s : Int) : Row := fun i => if i=s then !x i else x i
def edit (p q : Nat) := p ^^^ (1 <<< q)
def refresh (p a : Nat) := join 1 1816 a (p >>> 1816)
def periods (p a : Nat) : Nat → Nat
  | 0 => a
  | n+1 => refresh p (evolve (periods p a n) 12)
def changed (p q n d : Nat) := evolve (periods p (edit p q) n) d

theorem east_of (x : Row) (s : Int) (t : Nat) :
    Rightmost (run (alter x s) t) (run x t) (s+t) := by
  have h : Rightmost (alter x s) x s := by
    constructor
    · simp [alter]
    intro i l
    exact if_neg (by omega)
  exact h.after t

theorem just_one {x : Row} {p q : Nat} {z : Int} (h : Has x z 1840 p) :
    Has (alter x (z+q)) z 1840 (edit p q) := by
  intro i l
  rw [edit,Nat.testBit_xor,Nat.one_shiftLeft,Nat.testBit_two_pow,h i l]
  by_cases e : i=q
  · simp [alter,e]
  simp [alter,e,Ne.symm e,show (↑i:Int)≠↑q by omega]

theorem focus {x : Row} {p q : Nat} {z : Int}
    (fixed : ∀k : Nat,Has (run x (12*k)) (z+↑(12*k:Nat)) 1840 p)
    (l : q<1816) (n : Nat) :
    Has (run (alter x (z+q)) (12*n)) (z+↑(12*n:Nat)) 1840 (periods p (edit p q) n) := by
  induction n with
  | zero => simpa only [Nat.mul_zero,run,Int.natCast_zero,Int.add_zero,periods] using
      just_one (q:=q) (x:=x) (z:=z) (p:=p) (by simpa only [Nat.mul_zero,run,Int.natCast_zero,
        Int.add_zero] using (fixed 0))
  | succ n ih =>
    have v := ih.after (m:=1816) 12 (by decide)
    rw [←run_add,←Nat.mul_succ,Int.add_assoc,←Int.natCast_add,←Nat.mul_succ] at v
    have tail : Has (run (alter x (z+q)) (12*(n+1)))
        (z+↑(12*(n+1):Nat)+↑(1816:Nat)) 24 (p >>> 1816) := by
      intro i e
      rw [Nat.testBit_shiftRight,fixed (n+1) _ (by omega),
        (east_of x (z+q) (12*(n+1))).2 _ (by omega)]
      congr 1;omega
    exact v.append tail

theorem onward {x : Row} {p q : Nat} {z : Int}
    (fixed : ∀k : Nat,Has (run x (12*k)) (z+↑(12*k:Nat)) 1840 p)
    (l : q<1816) (n d : Nat) (e : d≤12) :
    Has (run (alter x (z+q)) (12*n+d)) (z+↑(12*n+d:Nat)) 1816 (changed p q n d) := by
  rw [run_add,Int.natCast_add,←Int.add_assoc]
  exact (focus fixed l n).after d (by omega)

theorem fixed (u v : Word) (a : Bool) (k j n : Nat) :
    Has (run (run (row u v a) (clock k+j)) (12*n))
      (base u.length (clock k+j)+↑(12*n:Nat)) 1840 (frame a (phase k+j)) := by
  rw [←run_add,show base u.length (clock k+j)+↑(12*n:Nat)=
    base u.length (clock k+(j+12*n)) by unfold base;omega,Nat.add_assoc]
  have h := during u v a k (j+12*n)
  rw [←frame_wrap a (phase k+(j+12*n)),show (phase k+(j+12*n))%12=(phase k+j)%12 by omega,
    frame_wrap] at h
  exact h

end Rule30.TrackFugue
