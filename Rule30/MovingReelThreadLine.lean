import Rule30.MovingReelThreadStep

/-!
For each of the two seeds exactly one input site is variable.
The left field is eventually periodic and the right is blank.
-/
namespace Rule30.MovingReel.Thread
open Center.Reverse (word)
open ForwardLoom.Braid (view view_run)
open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (determines)

def seed (b : Bool) : Row := fun j=>
  if j< -1 then field j else if j= -1 then b else (11:Nat).testBit j.toNat
def position (k : Nat) : Int := -18*↑k
def block (z : Row) (k : Nat) := view (run z (39*k)) (position k)

theorem common (a b : Bool) (j : Int) (l : j≠ -1) : seed a j=seed b j := by
  simp only [seed,if_neg l]

theorem blank (b : Bool) (j : Int) (l : 4≤j) : seed b j=false := by
  rw [seed,if_neg (by omega),if_neg (by omega),
    ←show 11%2^4=11 by decide,Nat.testBit_mod_two_pow,
    decide_eq_false (by omega : ¬j.toNat<4),Bool.false_and]

theorem initial (b : Bool) : Live (seed b) b := by
  refine ⟨fun j l=>by rw [seed,if_pos l],?_⟩
  cases b <;> decide +kernel

theorem next (z : Row) (k : Nat) : block z (k+1)=view (run (block z k) 39) (-18) := by
  funext j
  rw [block,block,view_run,view,view,view,Nat.mul_succ,run_add]
  congr 1;unfold position;omega

variable {z : Row} {b : Bool}

theorem Live.pin (h : Live z b) : z (-1)=b := by
  have f := Center.word_bit z (-1) (show 0<5 by decide)
  rw [h.data] at f
  cases b <;> exact f.symm

theorem Live.invert (h : Live z b) : Live (toggle z) (!b) := by
  refine ⟨fun j l=>by rw [toggle,if_neg (by omega),h.wall _ l],?_⟩
  have g := h.data
  rw [word,h.pin] at g
  rw [word,toggle,if_pos rfl,h.pin,Center.words_equal (y:=z) (b:= -1+1)
    (fun i _=>by rw [toggle,if_neg (by omega)])]
  cases b <;> simp [token] at * <;> omega

theorem Live.move (h : Live z b) : Live (view (run z 39) (-18)) b := by
  have e := (h.along false).1
  rwa [after,normal,Bool.xor_false] at e

theorem Live.recur (h : Live z b) (k : Nat) : Live (block z k) b := by
  induction k with
  | zero =>
    rw [show block z 0=z by funext j;simp [block,view,position,run]]
    exact h
  | succ k ih => rw [next];exact ih.move

theorem Live.read (h : Live z b) (k : Nat) :
    run z (39*k) (position k-1)=b ∧ run z (39*k+7) (position k)=(!b) ∧
      run z (39*k+8) (position k-1)=b := by
  have a := h.recur k
  obtain ⟨f,g⟩ := (a.along false).2
  rw [normal,block,view_run,view,←run_add,Int.add_zero] at f
  rw [normal,block,view_run,view,←run_add] at g
  exact ⟨a.pin,f,g⟩

theorem periodic :
    ∃s r : Nat,0<r ∧ s+r≤2^78 ∧
      ∀b j,j≤(-59:Int)-s → seed b (j-r)=seed b j := by
  have h := (initial false).move.wall
  have f := determines (r:=seed false) (a:= -59) (d:=57) (by decide)
    (t:=39) (s:=0) (by decide) (by
      intro i l
      have e := h (i+57) (by omega)
      rw [view,show (-18:Int)+(i+57)=i+39 by omega] at e
      rw [right,right,run,Int.natCast_zero,Int.add_zero]
      change run (seed false) 39 (i+39)=seed false (i+57)
      rw [e,seed,if_pos (by omega)])
  obtain ⟨s,r,p,q,e⟩ := f.repeats
  refine ⟨s,r,p,q,fun b j l=>?_⟩
  rw [common b false _ (by omega),common b false j (by omega),e j l]

end Rule30.MovingReel.Thread
