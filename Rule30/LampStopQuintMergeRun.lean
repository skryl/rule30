import Rule30.LampStopQuintMergeCards
import Rule30.LampStopQuintPin

/-!
The same canonical register executes any mixture of permutations
and erasures. Supply takes an arbitrary western continuation. The
plain board ends in the alternating stock. An alarm can occupy that
same continuation instead.
-/
namespace Rule30.LampStop.Quint.Merge
open HiddenTile (Strip)
open HiddenTile.Restart (Past)
open Borrow.Toggle (Word)
set_option Elab.async false
set_option maxHeartbeats 1800000

def bundle (j : Int) (a : Op) (s : State) (y : Row) :=
  plant j (initial s) (plant (j-4) (first a s) (plant (j-8) (second a s)
    (face (j-12) (a.apply s) y)))

def supply (z : Row) (j : Int) : List Op → Row
  | [] => z
  | a :: v => bundle j a 0 (supply z (j-12) v)

def load (z : Row) (j : Int) (v : List Op) (s : State) := face j s (supply z j v)
def board := load (fun i => decide (i%2=0))

variable {z : Row} {j k : Int} {x y : Row} {v w : List Op} {s : State} {a : Op}

theorem physical (h : Fits x j (load z j v s)) : Strip x (j-13) 14 (initial s).bits := by
  intro i l
  rw [h _ (by omega)]
  exact face_sites _ _ _ i l

theorem same (j : Int) (a : Op) (s : State) (y : Row) (i : Int) (l : i<j-13) :
    bundle j a 0 y i=bundle j a s y i := by
  unfold bundle
  apply first_link a s j _ _ (sites (fun _ _ => rfl)) (sites (fun _ _ => rfl)) _ _ l
  rw [show j-8=j-4-4 by omega]
  apply second_link a s (j-4) _ _ (sites (fun _ _ => rfl)) (sites (fun _ _ => rfl))
  rw [show j-12=j-4-4-4 by omega]
  apply third_link a s (j-4-4) _ _ (face_sites _ _ _) (face_sites _ _ _)
  intro k r
  rw [face,face,if_pos r,if_pos r]

theorem start (h : Fits x j (load z j (a::v) s)) :
    Fits x j (bundle j a s (supply z (j-12) v)) := by
  intro i l
  rw [h _ l,load,face,supply]
  split
  · rename_i z
    exact same _ _ _ _ _ z
  · rename_i z
    rw [bundle,plant,if_neg z,if_pos l]

theorem one (h : Fits x j (load z j (a::v) s)) :
    Fits (run x 30) (j-12) (load z (j-12) v (a.apply s)) := by
  have z := start h
  rw [bundle] at z
  have u := step z (valid _)
  have f := step u (first_valid _ _)
  rw [show j-4-4=j-8 by omega] at f
  have k := step f (second_valid _ _)
  rw [←run_add,←run_add,show j-8-4=j-12 by omega] at k
  exact k

theorem travel (h : Fits x j (load z j (v ++ w) s)) :
    Fits (run x (30*v.length)) (j-12*↑v.length) (load z (j-12*↑v.length) w (eval v s)) := by
  induction v generalizing x j s with
  | nil => simp only [List.nil_append] at h;simpa [eval,Rule30.run] using h
  | cons a v ih =>
    rw [List.cons_append] at h
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,run_add,eval,
      show j-12*↑(v.length+1:Nat)=j-12-12*↑v.length by omega]
    exact ih (one h)

theorem read (h : Fits x j (load z j (v ++ w) s)) :
    run x (30*v.length) (j-12*↑v.length-2)=decide (eval v s=0) ∧
    run x (30*v.length) (j-12*↑v.length-3)=decide (eval v s=2) := by
  have z := physical (travel h)
  have a := z 11 (by decide)
  have b := z 10 (by decide)
  rw [show j-12*↑v.length-13+↑(11:Nat)=j-12*↑v.length-2 by omega] at a
  rw [show j-12*↑v.length-13+↑(10:Nat)=j-12*↑v.length-3 by omega] at b
  have k : ∀s : State, (initial s).bits.testBit 11=decide (s=0) ∧
      (initial s).bits.testBit 10=decide (s=2) := by decide +kernel
  exact ⟨a.trans (k _).1,b.trans (k _).2⟩

theorem run_prefix (h : Fits x j (board j (v ++ w) s)) :
    Fits (run x (30*v.length)) (j-12*↑v.length) (board (j-12*↑v.length) w (eval v s)) :=
  travel h

theorem mark (j : Int) (v : List Op) (s : State) :
    run (board j v s) (30*v.length) (j-12*↑v.length-2)=decide (eval v s=0) := by
  have z : Fits (board j v s) j (board j (v ++ []) s) := by
    rw [List.append_nil];exact fun _ _ => rfl
  exact (read (z:=fun i => decide (i%2=0)) z).1


private theorem under (h : Past y k) (l : k≤j-3) (w : Word) :
    Past (plant j w y) (k-40) := by
  intro i e
  rw [plant,if_pos (by omega)]
  exact h.underneath (j:=j-3) l _ _ i e

theorem west (h : Past z k) (j : Int) (v : List Op) (l : k≤j-13-12*↑v.length) :
    Past (supply z j v) (k-120*↑v.length) := by
  induction v generalizing j with
  | nil => simpa [supply] using h
  | cons a v ih =>
    rw [List.length_cons] at l
    rw [supply,bundle,List.length_cons,
      show k-120*↑(v.length+1:Nat)=k-120*↑v.length-40-40-40 by omega]
    apply under _ (by omega)
    apply under _ (by omega)
    apply under _ (by omega)
    intro i e
    rw [face,if_pos (by omega)]
    exact ih (j-12) (by omega) i e

theorem exterior (j : Int) (v : List Op) (s : State) :
    Past (board j v s) (j-13-132*↑v.length) ∧
    (∀i,j<i → board j v s i=false) ∧
    ∀r i,i<j-13 → board j v s i=board j v r i := by
  refine ⟨?_,?_,?_⟩
  · intro i l
    rw [board,load,face,if_pos (by omega)]
    exact west (z:=fun i => decide (i%2=0)) (k:=j-13-12*↑v.length)
      (fun _ _ => rfl) j v (by omega) i (by omega)
  · intro i l
    rw [board,load,face,if_neg (by omega),if_neg (by omega)]
  intro r i l
  rw [board,load,load,face,face,if_pos l,if_pos l]

end Rule30.LampStop.Quint.Merge
