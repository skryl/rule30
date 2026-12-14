import Rule30.QuickTwentyCausal

/-!
Every full twenty-tick pass retains the finite input in its right
half. Its rightmost one advances by twenty sites per pass.
-/
namespace Rule30.Quick.Seven.Repeater
open Jump (saved time)
open Twenty (round)

private theorem retained {x y k : Nat} (e : round x k=round y k) : x=y := by
  induction k with
  | zero => exact e
  | succ k ih =>
    exact ih (Decade.unique (n:=20) (f:=Twenty.schedule) e)

private theorem moves {x y : Nat} (h : Watched.Top x y) (k : Nat) :
    Watched.Top (round x k) (y+20*k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact Decade.length ih Twenty.schedule 20

variable (n : Nat) (g : Fin 16) (a b : Bool) (w : List Bool) (k : Nat)

def store (k : Nat) := round (entry n g a b (saved w)) k

theorem stored :
    run ((code n g).row (a::b::w)) (date n+20*k)=Twenty.row (store n g a b w k) := by
  rw [encoded,run_add,operating,Twenty.full (receiver _ _ _ _ _).2.1.1];rfl

theorem extent : Watched.Top (store n g a b w k) (2*time n+55+w.length+20*k) := by
  have p := Watched.terminated w
  have y : Watched.Top (frame n g a b (saved w)) (time n+37+w.length) := by
    have same (i : Nat) : (frame n g a b (saved w)).testBit (time n+37+i)=(saved w).testBit i := by
      have e := after n g a b (saved w) i
      rw [initial,show (↑(time n):Int)+38+↑i=1+↑(time n+37+i) by omega,Decade.east] at e
      exact e
    constructor
    · rw [same];exact p.1
    intro j l
    obtain ⟨i,rfl⟩ : ∃ i : Nat, j=time n+37+i := ⟨j-(time n+37),by omega⟩
    rw [same]
    exact p.2 _ (by omega)
  rw [show 2*time n+55+w.length+20*k=time n+37+w.length+time n+18+20*k by omega]
  exact moves (Decade.length (Decade.length y _ _) _ _) _

theorem recover {c d : Bool} {v : List Bool}
    (e : ∀ j : Nat, run ((code n g).row (a::b::w)) (date n+20*k) (1+↑j) =
      run ((code n g).row (c::d::v)) (date n+20*k) (1+↑j)) :
    a=c ∧ b=d ∧ w=v := by
  have h : store n g a b w k=store n g c d v k := by
    apply Nat.eq_of_testBit_eq
    intro i
    have p := e i
    rw [stored,stored,Twenty.row,Twenty.row,Decade.east,Decade.east] at p
    exact p
  have p : frame n g a b (saved w)=frame n g c d (saved v) :=
    Decade.unique (f:=Jump.schedule) (n:=time n) (Decade.unique (f:=control (Jump.positive g))
      (n:=18) (retained (k:=k) h))
  have same : initial n g a b (saved w)=initial n g c d (saved v) := by
    rw [initial,initial,p]
  have x := congrFun same ↑(Jump.first n)
  have y := congrFun same ↑(Jump.second n)
  rw [raw,raw n g c d,if_pos rfl,if_pos rfl] at x
  have l : (↑(Jump.second n):Int)≠↑(Jump.first n) := by unfold Jump.second Jump.first;omega
  rw [raw,raw n g c d,if_neg l,if_neg l,if_pos rfl,if_pos rfl] at y
  have q : saved w=saved v := by
    apply Nat.eq_of_testBit_eq
    intro j
    have s := congrFun same (↑(time n)+38+↑j)
    rw [after,after] at s
    exact s
  apply Jump.recover n g a b w (k:=0)
  intro j
  rw [Jump.encoded,Jump.encoded,x,y,q]

end Rule30.Quick.Seven.Repeater
