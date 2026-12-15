import Rule30.TwoSixValvePipeGate

/-!
The pipeline performs the full arithmetic sweep. The operational
Flow rules have no digit list argument. Each digit after the first
is read again at the next physical acceptance.
-/
namespace Rule30.Two.Six.Valve.Pipe
open Ray.Field (Board Calibrated)
open Log (address Holds)

variable {s : Board} {o a b i x y : Nat} {w xs tail : List Nat}

theorem head_value (h : Holds (s.after a) o (w++(y::xs)++tail)) :
    Log.cell (s.after a) o w.length=y := by
  rw [h.word _ (by simp),List.getElem_append_left (by simp),
    List.getElem_append_right (Nat.le_refl _)]
  simp

theorem operands (h : Calibrated s) (g : Holds (s.after a) o (w++(y::xs)++tail)) (i : Nat) :
    letter s (station s i a) o w.length=y ∧
    nextBit s (station s i a) o w.length xs.length=data xs 0 := by
  rw [letter_eq h,head_value g,nextBit,letter_eq h]
  refine ⟨rfl,?_⟩
  cases xs with
  | nil => rfl
  | cons z xs =>
    rw [if_neg (by simp),g.word _ (by simp),List.getElem_append_left (by simp),
      List.getElem_append_right (by omega)]
    simp [data,Nat.add_sub_cancel_left]

theorem execute (h : Calibrated s) (r : Head s) (g : Holds (s.after a) o (w++xs++tail))
    (l : 10≤address o (w++xs++tail).length) (d : Allowed xs) (p : x<6) (mode : Mode)
    (e : Log.send (s.after a) o (sweep mode x xs)=s.after b) :
    Flow s o mode (station s (address o (w++xs++tail).length) a) x w.length xs.length
      (station s (address o (w++xs++tail++sweep mode x xs).length) b) := by
  induction xs generalizing w tail a x with
  | nil =>
    rw [sweep,Log.send_cons] at e
    change Log.write (s.after a) o (gate mode x 0 0)=s.after b at e
    rw [←at_row] at e
    have t := congrArg Board.width e
    simp only [Board.after] at t
    rw [sweep,show b=arrival s o a (gate mode x 0 0) by omega]
    exact .last (stored h r g l mode p (by decide) (by decide))
  | cons y xs ih =>
    have q : y<6 := d 0
    have f : data xs 0<6 := d 1
    let digit := gate mode x y (data xs 0)
    have j : digit<7 := Nat.lt_trans (bounded mode p q) (by decide)
    let a' := arrival s o a digit
    have t : Holds (s.after a') o ((w++[y])++xs++(tail++[digit])) := by
      unfold a'
      rw [at_row]
      simpa only [List.append_assoc,List.singleton_append] using g.write j
    have b' : 10≤address o ((w++[y])++xs++(tail++[digit])).length := by
      simp only [address,List.length_append,List.length_cons,List.length_singleton] at l ⊢
      omega
    have v : Log.send (s.after a') o (sweep mode y xs)=s.after b := by
      unfold a'
      rw [at_row]
      rw [sweep,Log.send_cons] at e
      exact e
    have z := ih t b' (fun k => d (k+1)) q v
    have m := stored h r g l mode p q f
    have c := operands h g (address o (w++(y::xs)++tail).length)
    rw [List.length_cons]
    refine Flow.more (v:=station s (address o (w++(y::xs)++tail++[digit]).length) a') ?_ ?_
    · rw [c.1,c.2]
      exact m
    rw [c.1,sweep]
    simp only [List.append_assoc,List.singleton_append,List.length_append,List.length_singleton] at z ⊢
    exact z

end Rule30.Two.Six.Valve.Pipe
