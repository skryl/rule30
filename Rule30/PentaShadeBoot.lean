import Rule30.PentaShadeExact

namespace Rule30.Penta.Shade
open Rotor.Front.Pair.Compass.Queue (Panel)
open HiddenTile.Ivy.Fifo (Word line)
open Veil (Key R rank period base)
set_option Elab.async false
variable {w z v : Word} {k i j s m t n : Nat} {p : CTS.Program} {q : Panel}

open Veil (cursor origin width)
open Veil.Boot (seek request last quiet offset size_start carry)

def view (q : Panel) (x : Row) (t : Nat) := q.after x (base (origin t))

def advance (p : CTS.Program) (q : Panel) (x : Row) (t : Nat) :=
  if t%8=0 then if request q x t then t+2 else 8*t+16
  else Veil.advance p q (view q x t) t

def walk (p : CTS.Program) (q : Panel) (x : Row) : Nat → Nat
  | 0 => 0
  | i+1 => advance p q x (walk p q x i)

def read (q : Panel) (x : Row) (t : Nat) := Veil.head q (view q x t) t

theorem raw (q : Panel) (x : Row) (t : Nat) :
    read q x t=q.after x (base (origin t)+Veil.readAt t) (q.tap (rank (cursor t))) := by
  rw [read,view,Veil.head,q.plus]

variable (p : CTS.Program) (q : Panel) (w z : Word)

theorem flag (i : Nat) (h : i<w.length) :
    request q (row q w z) (seek i)=last w.length i := by
  rw [request,offset,size_start,Nat.add_sub_cancel]
  exact ((load_ok q w (w++z) (w++z).length).2 i (by simp;omega)).1

theorem seek_step (i : Nat) (h : i<w.length) :
    walk p q (row q w z) i=seek i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [walk,ih (by omega),advance,if_pos (quiet i),flag q w z i (by omega),
      last,decide_eq_false (by omega),if_neg (by decide),carry]

theorem entrance (h : w≠[]) :
    walk p q (row q w z) w.length=Veil.start w.length := by
  have a := List.length_pos_iff.mpr h
  obtain ⟨i,hw⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt a)
  rw [hw,walk,seek_step p q w z i (by omega),advance,if_pos (quiet i),
    flag q w z i (by omega),last,decide_eq_true (by omega),if_pos rfl,offset]

theorem route (k : Nat) (h : line p w k≠[]) :
    let t := clock p q w z k
    t%8≠0 ∧ cursor t=k ∧ origin t=w.length ∧
      view q (row q w z) t=q.stream (start q w z) := by
  have a := Veil.earlier_live p w k h
  have g := loaded q w z
  obtain ⟨e,_,v,_⟩ := Veil.layout p q w g k a
  dsimp only
  rw [alignment,view,v,reset]
  refine ⟨?_,e,rfl,rfl⟩
  rw [(Veil.certified p q w g k a).2]
  exact Veil.Boot.busy _ _ _ _ h

theorem arrive (k : Nat) (h : line p w k≠[]) :
    walk p q (row q w z) (w.length+k)=clock p q w z k := by
  induction k with
  | zero =>
    rw [Nat.add_zero,entrance p q w z h]
    rfl
  | succ k ih =>
    have a := Veil.earlier_live p w (k+1) h k (by omega)
    obtain ⟨b,_,_,c⟩ := route p q w z k a
    rw [←Nat.add_assoc,walk,ih a,advance,if_neg b,c,alignment,alignment,Veil.opening]

theorem observe (k : Nat) (h : line p w k≠[]) :
    let t := walk p q (row q w z) (w.length+k)
    t%8≠0 ∧ cursor t=k ∧ read q (row q w z) t=(line p w k).head?.getD false := by
  dsimp only
  rw [arrive p q w z k h]
  obtain ⟨a,b,c,d⟩ := route p q w z k h
  refine ⟨a,b,?_⟩
  rw [read,d,alignment]
  exact Veil.read_phase p q w (loaded q w z) k h

end Rule30.Penta.Shade
