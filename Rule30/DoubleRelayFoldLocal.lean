import Rule30.DoubleRelayFoldProbe

/-!
A clocked read of the current and next labels and raw DEC outcome.
No more than three high cells are sampled. All of them lie in the
future cone of the same fixed 235-cell interval around the head.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold
open Wire (Tape At site flow)

def high (x : Row) (s : Int) (n j : Nat) :=
  if j<n then some (run x (13*j) (s-9*j-18)) else none

def tap (x : Row) (s : Int) (i c j : Nat) :=
  if j<i then some false else high x s c (j-i)

def controller (x : Row) (s : Int) (i c : Nat) :=
  let read := tap x s i c
  let t := select (read 3) (read 4) (read 9)
  dispatch (t.during (restore t i (x s)) i)

variable {x y : Row} {s : Int} {m n i c : Nat} {q : Bool} {ds : Tape} {k : Part}

theorem raw (h : At m x ds q) (j : Nat) :
    high x (site m ds.length) ds.length j=ds[j]?.map classOf := by
  induction ds generalizing x q j with
  | nil => simp [high]
  | cons d ds ih =>
    cases j with
    | zero =>
      rw [high,if_pos (by rw [List.length_cons];omega),show 13*0=0 by rfl]
      simp only [run,Int.natCast_zero,Int.mul_zero,Int.sub_zero,List.getElem?_cons_zero,Option.map_some]
      exact congrArg some h.mark
    | succ j =>
      rw [List.getElem?_cons_succ,←ih h.next j,high,high,List.length_cons]
      simp only [Nat.succ_lt_succ_iff,show 13*(j+1)=13+13*j by omega,run_add]
      have e : site m (ds.length+1)-9*↑(j+1:Nat)-18=site m ds.length-9*j-18 := by
        unfold site Window.center;omega
      rw [e]

theorem field (h : At m x ds q) (i j : Nat) (l : j<10) :
    tap x (site m ds.length) i (min 10 ds.length) j=
    (List.replicate i 0++ds)[j]?.map classOf := by
  unfold tap
  by_cases p : j<i
  · rw [if_pos p,List.getElem?_append_left (by rw [List.length_replicate];exact p),
      List.getElem?_replicate_of_lt p];rfl
  rw [if_neg p,List.getElem?_append_right (by rw [List.length_replicate];omega),
    List.length_replicate,←raw h]
  simp only [high,show j-i<min 10 ds.length ↔ j-i<ds.length by omega]

theorem exit (e : i<k.steps) (h : stage k q i m x) :
    let n := (k.suffix i).length
    controller x (site m n) (phase n) (min 10 n)=dispatch (k.during q i) := by
  have a : At m x (k.suffix i) (k.gate q i) := h
  simp only [controller,Part.position e,field a i 3 (by decide),field a i 4 (by decide),
    field a i 9 (by decide),a.bit]
  exact Part.localExit q e

theorem same (e : ∀ j,s-216≤j → j≤s+18 → x j=y j) :
    controller x s i c=controller y s i c := by
  have a (j : Nat) (p : j≤9) : tap x s i c j=tap y s i c j := by
    have u : run x (13*(j-i)) (s-9*↑(j-i)-18)=run y (13*(j-i)) (s-9*↑(j-i)-18) := by
      apply light_cone
      intro k l r;exact e _ (by omega) (by omega)
    simp only [tap,high,u]
  simp only [controller,a 3 (by decide),a 4 (by decide),a 9 (by decide),
    e s (by omega) (by omega)]

end Rule30.Two.Feedback.Five.Watch.Fold
