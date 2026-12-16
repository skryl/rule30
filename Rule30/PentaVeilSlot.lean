import Rule30.PentaVeilRun

/-! Every appended symbol returns to the same raw ray which supplied
its phase. These two visits are in strict time order. -/
namespace Rule30.Penta.Veil
open Rotor.Front.Pair.Compass.Queue (Panel)
open HiddenTile.Ivy
open Fifo (line)
set_option Elab.async false

variable (p : CTS.Program) (q : Panel) (w : List Bool)

theorem fifo (k i : Nat) (d : Bool) (h : (line p w k)[i]?=some d) :
    (line p w (k+i)).head?=some d := by
  induction i generalizing k with
  | zero => simpa [List.head?_eq_getElem?] using h
  | succ i ih =>
    cases a : line p w k with
    | nil => simp [a] at h
    | cons b v =>
      rw [a,List.getElem?_cons_succ] at h
      have g : i<v.length := (List.getElem?_eq_some_iff.mp h).choose
      rw [show k+(i+1)=k+1+i by omega]
      apply ih (k+1)
      rw [update p w k b v a,List.getElem?_append_left g,h]

theorem back (k : Nat) (d : Bool) (u : List Bool) (h : line p w k=d::u)
    (i : Nat) (b : i<(issue p k d).length) :
    (line p w (k+(d::u).length+i)).head?=some (issue p k d)[i] := by
  rw [show k+(d::u).length+i=k+1+(u.length+i) by simp;omega]
  apply fifo
  rw [update p w k d u h,List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left,List.getElem?_eq_getElem b]

variable {s : Nat} (known : Loaded q w s)
include known

theorem order (k : Nat) (h : line p w k≠[]) :
    let x := q.stream s
    let t := opening p q x w.length k
    let z := opening p q x w.length (k+1)
    t<readAt t ∧ readAt t≤z ∧
    (0<(write p q x t).length →
      readAt t<due (origin t) (width t) (write p q x t).length ∧
      due (origin t) (width t) (write p q x t).length<z) := by
  have v := earlier_live p w k h
  have r := (certified p q w known k v).1.1
  obtain ⟨a,b,c,g⟩ := layout p q w known k v
  have z := List.length_pos_iff.mpr h
  exact times p q _ _ (by rw [c,b];exact r) (by rw [a,b];omega) g

theorem growing (k i : Nat) (h : line p w i≠[]) (l : k≤i) :
    opening p q (q.stream s) w.length k≤opening p q (q.stream s) w.length i := by
  induction i with
  | zero => simp [show k=0 by omega]
  | succ i ih =>
    rcases Nat.eq_or_lt_of_le l with rfl|r
    · exact Nat.le_refl _
    have v := earlier_live p w (i+1) h i (by omega)
    have a := order p q w known i v
    exact Nat.le_trans (ih v (by omega)) (Nat.le_trans (Nat.le_of_lt a.1) a.2.1)

theorem slot (k : Nat) (d : Bool) (u : List Bool) (h : line p w k=d::u)
    (i : Nat) (b : i<(issue p k d).length) :
    let x := q.stream s
    let t := opening p q x w.length k
    let e := k+(d::u).length
    let v := issue p k d
    let a := due w.length e v.length
    let z := opening p q x w.length (e+i)
    let r := q.tap (rank (e+i))
    write p q x t=v ∧ readAt t<a ∧ a<z ∧ z<readAt z ∧
      q.after x a r=mask q w.length s (e+i) ∧ q.after x (readAt z) r=v[i] := by
  let x := q.stream s
  let t := opening p q x w.length k
  let e := k+(d::u).length
  let v := issue p k d
  have live : line p w k≠[] := by simp [h]
  have h0 := earlier_live p w k live
  have g := (certified p q w known k h0).1.1
  rw [h] at g
  obtain ⟨a,c,f,_⟩ := layout p q w known k h0
  rw [h] at c
  have y : write p q x t=v := by
    rw [write,a,read_phase p q w known k live,h]
    rfl
  have eq := back p w k d u h i b
  have l : line p w (e+i)≠[] := by
    intro z
    rw [z] at eq
    contradiction
  have growth := growing p q w known (k+1) _ l (by unfold e;simp;omega)
  have j := (order p q w known k live).2.2
  rw [y,f,c] at j
  obtain ⟨j₁,j₂⟩ := j (Nat.zero_lt_of_lt b)
  refine ⟨y,j₁,Nat.lt_of_lt_of_le j₂ growth,(order p q w known _ l).1,
    measured q _ _ _ _ _ g b,?_⟩
  have b' := read_phase p q w known _ l
  rw [eq,head,(layout p q w known _ (earlier_live p w _ l)).1] at b'
  exact b'

end Rule30.Penta.Veil
