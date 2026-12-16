import Rule30.PentaSpliceBellControl

/-! Track the physical register, operands, modes and generated high
bits on every prefix. Any subset of generated instructions may be
toggled as a diagnostic. Later commands arrive intact. -/
namespace Rule30.Penta.Splice.Bell
open Rule30.Two.Feedback.Five (Held packet)
open Rotor.Front.Pair.Compass.Queue.Flare.Tidepool (adjust intervene Film Free restarted)
open DoubleRelay.Bobbin.Track.Quiet.Beam (veto)
set_option Elab.async false
variable {x y : Row} {a : Int} {k n m : Nat} {p b d : Bool} {u v : Program}

private theorem snoc {P : Program → Prop} (start : P [])
    (more : ∀u p b,P u → P (u++[(p,b)])) (u : Program) : P u := by
  have h (w : Program) : P w.reverse := by
    induction w with
    | nil => exact start
    | cons z w ih => obtain ⟨p,b⟩ := z;rw [List.reverse_cons];exact more _ _ _ ih
  simpa using h u.reverse

def current (x : Row) (n : Nat) (f : Schedule) (k : Nat) :=
  history x n f k (65*k)

theorem updated (x : Row) (n : Nat) (f : Schedule) (k : Nat) :
    current x n f (k+1)=run (adjust (current x n f k) 13 (wire n k) (f k)) 52 := by
  rw [current,history,show 65*(k+1)=65*k+13+52 by omega]
  exact (settled x n f k).edit 13 52 _ _

theorem prefixState (f : Schedule) (h : Ready x (u++v) d) :
    Held (focus (current x (u++v).length f u.length) (center (u++v).length u.length))
      (load v wall) (state (stateAt (tune f u) d)) := by
  induction u using snoc generalizing v with
  | start =>
    rw [List.nil_append] at h ⊢
    change Held (focus x (center v.length 0)) _ (state d)
    rw [show center v.length 0=base v.length by unfold center;simp]
    exact h
  | more u p b ih =>
    rw [List.append_assoc,List.singleton_append] at h ⊢
    have g := ih h
    rw [load] at g
    rw [show (u++[(p,b)]).length=u.length+1 by simp,updated,tuneLast,
      show ∀m,center m (u.length+1)=center m u.length-27 by intro m;unfold center;omega]
    exact crossed g (f u.length)

theorem unchanged (x : Row) (n : Nat) (f : Schedule) (l : k≤m)
    (t : Nat) (e : t<date k) :
    history x n f m t=history x n f k t := by
  induction m with
  | zero => rw [show k=0 by omega]
  | succ m ih =>
    by_cases g : k=m+1
    · rw [g]
    rw [history,intervene,if_pos (by unfold date at *;omega)]
    exact ih (by omega)

theorem terminal (f : Schedule) (h : Ready x u d) :
    Held (focus (current x u.length f u.length) (center u.length u.length))
      wall (state (stateAt (tune f u) d)) := by
  have q := prefixState (u:=u) (v:=[]) (x:=x) (d:=d) f (by simpa using h)
  rwa [List.append_nil,load] at q

theorem value (f : Schedule) (h : Ready x (u++v) d) :
    let n := (u++v).length
    history x n f n (65*u.length) (center n u.length+7)=stateAt (tune f u) d := by
  have q := Splice.record (prefixState f h)
  rw [focus,Int.add_comm] at q
  dsimp only
  rw [unchanged x _ f (show u.length≤(u++v).length by simp) _ (by unfold date;omega)]
  exact q

theorem generated (f : Schedule) (h : Ready x (u++(p,b)::v) d) :
    let n := (u++(p,b)::v).length
    let k := u.length
    let A := history x n f n
    let s := stateAt (tune f u) d
    A (65*k) (center n k-1)=b ∧ A (65*k) (center n k+7)=s ∧
    A (date k) (center n k-17)=p ∧ A (date k) (wire n k)=((b || s) ^^ f k) ∧
    A (65*(k+1)) (center n (k+1)+7)=op (p ^^ f k) b s := by
  let n := (u++(p,b)::v).length
  let k := u.length
  let a := center n k
  have l : k+1≤n := by simp [k,n]
  have g := prefixState (x:=x) (u:=u) (v:=(p,b)::v) (d:=d) f h
  rw [load] at g
  obtain ⟨t,w,c,r⟩ := command g
  have z : history x n f n (date k)=adjust (current x n f k) 13 (wire n k) (f k) := by
    rw [unchanged x n f l _ (by unfold date;omega),history]
    exact (settled x n f k).edit 13 0 _ _
  have y := Splice.record (crossed g (f k))
  rw [focus] at y
  dsimp only
  rw [unchanged x n f (show k≤n by omega) _ (by unfold date;omega),z,
    unchanged x n f l _ (by unfold date;omega)]
  refine ⟨t,w,?_,?_,?_⟩
  · rw [adjust]
    split
    · rw [veto,if_neg (by unfold wire;omega : center n k-17≠wire n k)];exact r
    exact r
  · rw [adjust]
    split <;> rename_i j
    · rw [veto,if_pos rfl,j,Bool.xor_true]
      exact congrArg Bool.not c
    rw [show f u.length=false by exact Bool.eq_false_iff.mpr j,Bool.xor_false]
    exact c
  change current x n f (k+1) (center n (k+1)+7)=_
  rw [updated,show center n (k+1)+7=7+(center n k-27) by unfold center;omega]
  exact y

end Rule30.Penta.Splice.Bell
