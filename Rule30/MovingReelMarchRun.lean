import Rule30.MovingReelMarchColumn
import Rule30.ForwardLoomBraidRun

/-!
A single orbit hands the bit to a fresh station every 26 ticks.
Both choices use one fixed eventually periodic tape to the west.
They can differ initially at just site 3.
-/
namespace Rule30.MovingReel.March
open ForwardLoom.Braid (view view_run)
open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (determines)
open Center.Reverse (word)

def position (k : Nat) : Int := -13*↑k
def station (z : Row) (k : Nat) := view (run z (26*k)) (position k)
def seed (b : Bool) : Row := fun j=>
  if j<0 then field j else (if j=3 then b else (82:Nat).testBit j.toNat)

theorem startRow (b : Bool) : Live (seed b) b := by
  refine ⟨fun j h=>by rw [seed,if_pos h],?_⟩
  unfold Token;cases b <;> decide +kernel

theorem common (b c : Bool) (j : Int) (h : j≠3) : seed b j=seed c j := by
  simp [seed,h]

theorem rightExterior (b : Bool) (j : Int) (l : 7≤j) : seed b j=false := by
  rw [seed,if_neg (by omega),if_neg (by omega)]
  rw [←show 82%2^7=82 by decide,Nat.testBit_mod_two_pow,
    decide_eq_false (by omega : ¬j.toNat<7),Bool.false_and]

theorem leftExterior :
    ∃s p : Nat,0<p ∧ s+p≤2^52 ∧
      ∀b j,j≤(-40:Int)-s → seed b (j-p)=seed b j := by
  have h := (startRow false).returned.1
  have r := determines (r:=seed false) (a:= -40) (d:=39) (by decide)
    (t:=26) (s:=0) (by decide) (by
      intro i l
      rw [right,right,run,h _ (by omega),seed,if_pos (by omega)]
      congr 1;omega)
  obtain ⟨s,p,g,l,e⟩ := r.repeats
  refine ⟨s,p,g,l,fun b j u=>?_⟩
  rw [common b false _ (by omega),common b false j (by omega),e j u]

variable {z : Row} {b : Bool}

theorem Live.pin (h : Live z b) : z 3=b := by
  have u : 3<size b := by cases b <;> decide
  have g := Center.word_bit z 0 u
  rw [show (0:Int)+↑(3:Nat)=3 by decide,show word z 0 (size b)=input b from h.token] at g
  rw [←g];cases b <;> rfl

theorem Live.next (h : Live z b) : Live (view (run z 26) (-13)) b := by
  refine ⟨?_,?_⟩
  · intro j l
    rw [view,h.returned.1 _ (by omega),show (-13:Int)+j+13=j by omega]
  have q : word (view (run z 26) (-13)) 0 7=output b := by
    rw [Center.words_equal (y:=run z 26) (b:= -13)
      (fun i _=>by simp [view]),h.returned.2]
  rw [Token,←cropped _ _ _ 7 (by cases b <;> decide),q]
  cases b <;> rfl

theorem nextStation (z : Row) (k : Nat) :
    station z (k+1)=view (run (station z k) 26) (-13) := by
  funext i
  rw [station,station,view_run,view,view,view,Nat.mul_succ,run_add]
  congr 1
  unfold position;omega

theorem Live.recur (h : Live z b) (k : Nat) : Live (station z k) b := by
  induction k with
  | zero =>
    rw [station,Nat.mul_zero,run,show position 0=0 by decide,show view z 0=z by funext j;simp [view]]
    exact h
  | succ k ih => rw [nextStation];exact ih.next

theorem journey (b : Bool) (k : Nat) :
    run (seed b) (26*k) (position k+3)=b := ((startRow b).recur k).pin

theorem restored (h : Live z b) (k : Nat) :
    West (station z (k+1)) ∧ word (station z (k+1)) 0 7=output b := by
  refine ⟨(h.recur _).west,?_⟩
  rw [nextStation,Center.words_equal (y:=run (station z k) 26) (b:= -13)
    (fun i _=>by simp [view]),(h.recur k).returned.2]

end Rule30.MovingReel.March
