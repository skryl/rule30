import Rule30.PentaVeilMask

/-! An extra unused address just before each data tap gives a unary
end marker. These addresses and the independent mask taps fit in one
phase. This loader reads only the input, never its successors. -/
namespace Rule30.Penta.Veil.Boot
open Rotor.Front.Pair.Compass.Queue (Panel)
set_option Elab.async false

def seek (i : Nat) := 16*R i
def ray (i : Nat) := 3*i
def last (m i : Nat) := decide (i+1=m)
def probe (q : Panel) (x : Row) (i : Nat) := q.after x (seek i) (q.tap (ray i))

def flag (q : Panel) (s i : Nat) := probe q (q.stream s) i

theorem size (i : Nat) : 2^(ray i)=8^i := by rw [ray,Nat.pow_mul]
theorem flip (q : Panel) (s i : Nat) :
    flag q (s+8^i) i=(!flag q s i) := by
  rw [flag,flag,probe,probe,q.clock,q.clock,Nat.add_right_comm,←size,
    ←Nat.mul_one (2^(ray i)),q.stride]
  simp

theorem below (q : Panel) (s i j : Nat) (l : i<j) :
    flag q (s+8^j) i=flag q s i := by
  rw [flag,flag,probe,probe,q.clock,q.clock,Nat.add_right_comm,←size,
    ←Nat.mul_one (2^(ray j))]
  exact q.periodic _ _ _ _ (q.decreasing (by unfold ray;omega))

theorem still (q : Panel) (s i j : Nat) (l : i≤j) :
    flag q (s+2*8^j) i=flag q s i := by
  rw [flag,flag,probe,probe,q.clock,q.clock,Nat.add_right_comm,←scale,
    ←Nat.mul_one (2^(rank j))]
  exact q.periodic _ _ _ _ (q.decreasing (by unfold rank ray;omega))

theorem retain (q : Panel) (m s i j : Nat) (l : i<j) :
    mask q m (s+8^j) i=mask q m s i := by
  rw [mask,mask,Nat.add_right_comm,←size,←Nat.mul_one (2^(ray j))]
  exact q.periodic _ _ _ _ (q.decreasing (by unfold rank ray;omega))

def mark (q : Panel) (w : List Bool) (s i : Nat) :=
  if flag q s i=last w.length i then s else s+8^i

def load (q : Panel) (w : List Bool) : Nat → Nat
  | 0 => 0
  | i+1 =>
    let s := mark q w (load q w i) i
    if mask q w.length s i=w.getD i false then s else s+2*8^i

def seed (q : Panel) (w : List Bool) := load q w w.length
def board (q : Panel) (w : List Bool) := q.stream (seed q w)

theorem load_ok (q : Panel) (w : List Bool) (k : Nat) :
    load q w k ≤ 3*R k ∧ ∀ i<k,
    flag q (load q w k) i=last w.length i ∧
    mask q w.length (load q w k) i=w.getD i false := by
  induction k with
  | zero => simp [load,R]
  | succ k ih =>
    let s := mark q w (load q w k) k
    have a := Nat.pow_pos (a:=8) (n:=k) (by decide)
    have b : s≤3*R k+8^k := by unfold s mark;split <;> omega
    have c : flag q s k=last w.length k := by
      unfold s mark
      split
      · assumption
      · rename_i h
        rw [flip]
        exact (Bool.eq_not_of_ne (Ne.symm h)).symm
    have d (i : Nat) (l : i<k) :
        flag q s i=last w.length i ∧ mask q w.length s i=w.getD i false := by
      unfold s mark
      split
      · exact ih.2 _ l
      · rw [below q _ _ _ l,retain q _ _ _ _ l]
        exact ih.2 _ l
    rw [load,R]
    change (if mask q w.length s k=w.getD k false then s else s+2*8^k) ≤ _ ∧ _
    split
    · rename_i h
      refine ⟨by omega,?_⟩
      intro i l
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|u
      · exact ⟨c,h⟩
      · exact d i u
    · rename_i h
      refine ⟨by omega,?_⟩
      intro i l
      rw [still q _ _ _ (Nat.le_of_lt_succ l)]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|u
      · rw [turn]
        exact ⟨c,(Bool.eq_not_of_ne (Ne.symm h)).symm⟩
      · rw [kept q _ _ _ _ u]
        exact d i u

theorem signal (q : Panel) (w : List Bool) (i : Nat) (h : i<w.length) :
    probe q (board q w) i=last w.length i := ((load_ok q w w.length).2 i h).1

theorem calibrated (q : Panel) (w : List Bool) (i : Nat) (h : i<w.length) :
    mask q w.length (seed q w) i=w[i] := by
  rw [seed,((load_ok q w w.length).2 i h).2,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h]
  rfl

theorem bounded (q : Panel) (w : List Bool) : seed q w≤3*R w.length :=
  (load_ok q w w.length).1

end Rule30.Penta.Veil.Boot
