import Rule30.ForwardLoomPostingErase

/-! A written token stays in the tape while the prefix ahead of
it is consumed, including arbitrary intervening appends. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path
open Pulse (Word)
open CTS (Program)

theorem carried {p : Program} {w u v : Word} {i : Nat} {b : Bool}
    (h : (state p w i).tape=u++b::v) (r : Nat) (l : r≤u.length) :
    ∃ x y,(state p w (i+r)).tape=x++b::y ∧ x.length+r=u.length := by
  induction r with
  | zero => exact ⟨u,v,h,rfl⟩
  | succ r ih =>
    obtain ⟨x,y,e,k⟩ := ih (by omega)
    cases x with
    | nil => simp at k;omega
    | cons a x =>
      rw [List.length_cons] at k
      rw [List.cons_append] at e
      rw [←Nat.add_assoc,successor,CTS.next,e]
      cases a
      · exact ⟨x,y,rfl,by omega⟩
      exact ⟨x,y++p.rules (state p w (i+r)).phase,by simp,by omega⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path

namespace Rule30.SparseTag.Posting
open Offset (raw central chosen)
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)

variable (d m n : Nat) (b : Bool)

def altered (z : Nat) : Row :=
  let c := clock d m n b
  fun i => run (edit d m n b) (c.P*z-(station d m n).ticks) (i+↑(c.P*z:Nat))


private theorem retain (c : Clock) (t z : Nat) (p : Int) (y : Row)
    (e : t≤c.P*z) (f : Rightmost y (run c.x t) (p+↑t)) :
    Rightmost (fun i => run y (c.P*z-t) (i+↑(c.P*z:Nat))) (c.row z) p := by
  have g := Ruler.front f (c.P*z-t)
  have w (i : Int) :
      run y (c.P*z-t) (i+↑(c.P*z:Nat))=Ruler.frame y (c.P*z-t) (i+↑t) ∧
      c.row z i=Ruler.frame (run c.x t) (c.P*z-t) (i+↑t) := by
    rw [Clock.row,Ruler.frame,Ruler.frame,Ruler.frame,←run_add,Nat.add_sub_of_le e,
      show i+↑t+↑(c.P*z-t:Nat)=i+↑(c.P*z:Nat) by omega]
    exact ⟨rfl,rfl⟩
  constructor
  · dsimp only
    rw [(w _).1,(w _).2]
    exact g.1
  intro i l
  dsimp only
  rw [(w i).1,(w i).2]
  exact g.2 _ (by omega)

theorem persists (z : Nat) (h : age d (central (m+n))≤z) :
    let c := clock d m n b
    Rightmost (altered d m n b z) (c.row z)
      (c.tap (Select.address (d+1) (central (m+n))+1)) := by
  have e : (station d m n).ticks≤(clock d m n b).P*z :=
    Nat.mul_le_mul_left (clock d m n b).P h
  apply retain (clock d m n b) _ _ _ (edit d m n b) e
  rw [(actual d m n b).2.1,(actual d m n b).1]
  exact ⟨(single ..).mpr rfl,fun i l => Classical.byContradiction
      fun v => (Int.ne_of_gt l) ((single ..).mp v)⟩

end Rule30.SparseTag.Posting
