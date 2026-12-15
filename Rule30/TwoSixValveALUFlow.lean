import Rule30.TwoSixValveALUWrite

/-!
Sweep the current record with on-row arithmetic. Each following
digit is read from the new row. No earlier board is needed again.
-/
namespace Rule30.Two.Six.Valve.ALU
open Ray.Field (Board)
open Log (Holds address cell)

def flow (s : Board) (o : Nat) (mode : Mode) (a i : Nat) : Nat → Board
  | 0 => put s o mode a 0 0
  | k+1 =>
    let b := cell s o i
    let c := if k=0 then 0 else cell s o (i+1)
    let t := put s o mode a b c
    flow t o mode b (i+1) k

variable {o a b : Nat} {s : Board} {w xs tail : List Nat}

private theorem head_cell (h : Holds s o (w++(b::xs)++tail)) : cell s o w.length=b := by
  rw [h.word _ (by simp),List.getElem_append_left (by simp),
    List.getElem_append_right (Nat.le_refl _)]
  simp

private theorem right (h : Holds s o (w++(b::xs)++tail)) :
    (if xs.length=0 then 0 else cell s o (w.length+1))=data xs 0 := by
  cases xs with
  | nil => rfl
  | cons c xs =>
    rw [if_neg (by simp),h.word _ (by simp),List.getElem_append_left (by simp),
      List.getElem_append_right (by omega)]
    simp [data,Nat.add_sub_cancel_left]

theorem flow_eq (h : Holds s o (w++xs++tail)) (g : Allowed xs)
    (u : a<6) (mode : Mode) (r : Head s) (l : 10≤address o (w++xs++tail).length) :
    flow s o mode a w.length xs.length=Log.flow s o mode a w.length xs.length := by
  induction xs generalizing w tail s a with
  | nil =>
    rw [List.length_nil,flow,Log.flow]
    exact put_eq h l r mode u (by decide) (by decide)
  | cons b xs ih =>
    have y : b<6 := g 0
    have z : data xs 0<6 := g 1
    let d := gate mode a b (data xs 0)
    have v : d<7 := Nat.lt_trans (bounded mode u y) (by decide)
    have p : Holds (Log.write s o d) o ((w++[b])++xs++(tail++[d])) := by
      simpa only [List.append_assoc,List.singleton_append] using h.write v
    have k : 10≤address o ((w++[b])++xs++(tail++[d])).length := by
      simp only [address,List.length_append,List.length_cons,List.length_singleton] at l ⊢
      omega
    have f := ih p (fun j => g (j+1)) y (r.after h.good _) k
    rw [List.length_append,List.length_singleton] at f
    rw [List.length_cons,flow,Log.flow,head_cell h,right h,put_eq h l r mode u y z]
    exact f

end Rule30.Two.Six.Valve.ALU
