import Rule30.LampStopQuintBinaryLink
import Rule30.LampStopQuintRun

/-!
A raw binary command steers the same five states. At each 70-tick
boundary the next instruction is a single cell immediately west of
the active fourteen cells. Six cards deliver the ordinary Quint output
and a seventh hands it to the next binary command.
-/
namespace Rule30.LampStop.Quint.Binary
open HiddenTile (Strip)
set_option Elab.async false
set_option maxHeartbeats 1800000

def view (j : Int) (s : State) (y : Row) : Row := fun i =>
  if i<j-13 then y i else if i≤j then (head s).bits.testBit (i-(j-13)).toNat else false

def pack (j : Int) (b : Bool) (s : State) (y : Row) : Nat → Row
  | 0 => view j (advance b s) y
  | n+1 => plant j (word (n+1) b s) (pack (j-4) b s y n)

def tape (j : Int) : List Bool → Row
  | [] => fun i => decide (i%2=0)
  | b :: v => pack j b 0 (tape (j-28) v) 7

def board (j : Int) (v : List Bool) (s : State) := view j s (tape j v)

variable {x y : Row} {j : Int} {s : State} {v w : List Bool} {b : Bool} {k m : Nat}

theorem strip (h : Fits x j (pack j b s y m)) :
    Strip x (j-13) 14 (word m b s).bits := by
  cases m with
  | zero =>
    intro i l
    rw [h _ (by omega),pack,view,if_neg (by omega),if_pos (by omega),
      show (j-13+↑i-(j-13)).toNat=i by omega]
    rfl
  | succ m => rw [pack] at h;exact sites h

theorem fix (j : Int) (b r : Bool) (s t : State) (y : Row) (m : Nat) (l : m≤6)
    (i : Int) (e : i<j-13) :
    pack j b s y m i=pack j r t y m i := by
  have z (b : Bool) (s : State) : pack j false 0 y m i=pack j b s y m i := by
    induction m generalizing j i with
    | zero => rw [pack,pack,view,view,if_pos e,if_pos e]
    | succ m ih =>
      rw [pack,pack]
      exact next m (by omega) b s j _ _ (strip (fun _ _ => rfl)) (strip (fun _ _ => rfl))
        (fun a u => ih _ (by omega) _ u) i e
  exact (z b s).symm.trans (z r t)

theorem install (h : Fits x j (board j (b :: v) s)) :
    Fits x j (pack j b s (tape (j-28) v) 7) := by
  intro i l
  rw [h _ l,board,view,tape]
  split
  · rename_i e
    rw [pack,pack]
    exact first b s j _ _ (strip (fun _ _ => rfl)) (strip (fun _ _ => rfl))
      (fix (j-4) b b 0 s _ 6 (by decide)) i e
  · rename_i e
    rw [pack,plant,if_neg e,if_pos l]
    rfl

theorem through (h : Fits x j (pack j b s y m)) (l : k≤m) (a : m≤7) :
    Fits (run x (10*k)) (j-4*↑k) (pack (j-4*↑k) b s y (m-k)) := by
  induction k generalizing m x j with
  | zero => simpa [run] using h
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [pack] at h
      have z := step h (verified _ (by omega) a _ _)
      rw [Nat.mul_succ,Nat.add_comm,run_add,Nat.succ_sub_succ_eq_sub,
        show j-4*↑(k+1:Nat)=j-4-4*↑k by omega]
      exact ih z (by omega) (by omega)

theorem one (h : Fits x j (board j (b :: v) s)) :
    Fits (run x 70) (j-28) (board (j-28) v (advance b s)) := by
  have z := through (install h) (k:=7) (by decide) (by decide)
  rw [show j-4*↑(7:Nat)=j-28 by omega] at z
  exact z

theorem run_prefix (h : Fits x j (board j (v ++ w) s)) :
    Fits (run x (70*v.length)) (j-28*↑v.length)
      (board (j-28*↑v.length) w (eval v s)) := by
  induction v generalizing x j s with
  | nil => simp only [List.nil_append] at h;simpa [eval,Rule30.run] using h
  | cons b v ih =>
    rw [List.cons_append] at h
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,run_add,eval,
      show j-28*↑(v.length+1:Nat)=j-28-28*↑v.length by omega]
    exact ih (one h)

theorem pulse (h : Fits x j (board j (b :: v) s)) :
    Strip (run x 60) (j-24-13) 14 (initial (advance b s)).bits := by
  have z := strip (through (install h) (k:=6) (by decide) (by decide))
  rw [show j-4*↑(6:Nat)=j-24 by omega] at z
  exact z

theorem read (h : Fits x j (board j v s)) (l : 0<v.length) :
    run x (70*v.length-10) (j-28*↑v.length+2)=decide (eval v s=0) := by
  induction v generalizing x j s with
  | nil => contradiction
  | cons b v ih =>
    by_cases e : v=[]
    · subst v
      have z := pulse h 11 (by decide)
      rw [show j-24-13+↑(11:Nat)=j-28*↑([b].length:Nat)+2 by simp;omega] at z
      have q : ∀i : State,(initial i).bits.testBit 11=decide (i=0) := by decide +kernel
      exact z.trans (q _)
    have u : 0<v.length := by cases v <;> simp_all
    rw [List.length_cons,show 70*(v.length+1)-10=70+(70*v.length-10) by omega,
      run_add,eval,show j-28*↑(v.length+1:Nat)+2=j-28-28*↑v.length+2 by omega]
    exact ih (one h) u

theorem mark (j : Int) (v : List Bool) (s : State) (l : 0<v.length) :
    run (board j v s) (70*v.length-10) (j-28*↑v.length+2)=decide (eval v s=0) :=
  read (s:=s) (v:=v) (j:=j) (fun _ _ => rfl) l

end Rule30.LampStop.Quint.Binary
