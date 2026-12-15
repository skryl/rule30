import Rule30.TwoSixAlert

/-!
Load the serial tape behind the receiver. Its lower program depends
on the candidate halt bits and the data ports alone. Both possible
answers give exactly the same lower tape at the receiver deadline.
-/
namespace Rule30.Two.Six.Chain.Alert
open Ruler
open Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade (aim)

def face (p : Pair) (a b : Bool) : Row := fun i =>
  if -19≤i ∧ i≤16 then (word p a b).testBit (i+19).toNat else false

def back (p : Pair) (v : Bus) (n : Nat) :=
  aim (face p false false) (fun i => load (-6) v n (i+13)) (-19) 13 (16*n)

def row (p : Pair) (v : Bus) (n : Nat) (a b : Bool) : Row := fun i =>
  if i< -19 then back p v n i else face p a b i

variable {p : Pair} {x y : Row} {v : Bus} {a b c : Bool} {n : Nat} {i : Int}

theorem support (p : Pair) (v : Bus) (a b : Bool) (l : i< -19-16*n ∨ 8<i) :
    row p v n a b i=false := by
  rw [row]
  split
  · rw [back,aim.outside _ _ _ _ _ _ (by omega),face,if_neg (by omega)]
  rw [face]
  split
  · have h : ∀ r s u w : Bool, ∀ j : Fin 36, 28≤j.val →
        (word (r,s) u w).testBit j.val=false := by decide +kernel
    exact h p.1 p.2 a b ⟨(i+19).toNat,by omega⟩ (by simp;omega)
  rfl

theorem head (p : Pair) (v : Bus) (n : Nat) (a b : Bool) : Header (row p v n a b) p a b := by
  intro k l
  rw [row,if_neg (by omega),face,if_pos (by omega),show (-19+↑k+19:Int).toNat=k by omega]

theorem data (p : Pair) (v : Bus) (n : Nat) (a b : Bool) (l : i≤5) :
    row p v n a b i=back p v n i := by
  rw [row]
  split
  · rfl
  rw [back,aim.outside _ _ _ _ _ _ (by omega),face,face,if_pos (by omega),if_pos (by omega)]
  have h : ∀ r s u w : Bool, ∀ j : Fin 25,
      (word (r,s) u w).testBit j.val=(word (r,s) false false).testBit j.val := by decide +kernel
  exact h p.1 p.2 a b ⟨(i+19).toNat,by omega⟩

theorem early (u : Set (row p v n a b) y c) (l : i<6) :
    y i=run (back p v n) 1 i := by
  rw [u.2 _ (by omega)]
  simp only [run,Rule30.step]
  rw [data _ _ _ _ _ (by omega),
    data _ _ _ _ _ (i:=i) (by omega)]
  by_cases e : i+1≤5
  · rw [data _ _ _ _ _ e]
  have r : back p v n i=true := by
    rw [← data p v n a b (by omega),show i=5 by omega]
    exact ((head p v n a b) 24 (by decide)).symm.trans (ports p a b).1
  simp [r,localRule]

theorem loaded (u : Set (row p v n a b) y c) :
    Match (run y 12) (load (-6) v n) (-6) n := by
  intro k l r
  have e : run y 12 k=run (run (back p v n) 1) 12 k :=
    light_cone (fun _ _ w => early u (by omega))
  have t : frame (back p v n) 13 (k-13)=load (-6) v n (k-13+13) :=
    aim.correct _ _ _ _ _ _ (by omega) (by omega)
  rw [frame,show k-13+↑(13:Nat)=k by omega,Int.sub_add_cancel] at t
  rw [e,← run_add]
  exact t

theorem ready (g : (a && b)=false) (u : Set (row p v n a b) y c) :
    Ready (run y 12) (-6) v n ∧ run y 12 (-6)=c := by
  have w := (head p v n a b).relay g u
  exact ⟨compiled _ _ _ (loaded u) w.2,w.1⟩

end Rule30.Two.Six.Chain.Alert
