import Rule30.ForwardChainWalk

/-!
At the fourth sample one cell stores the selected answer. Replacing
that cell alone gives a new selection for the next record. Every bit
of the unread stock is preserved. The ordinary handoff is the special
case in which the cell keeps its computed value.
-/
namespace Rule30.Twin.Dual.Chain
open RingScan RingScan.Carry

def revise (x : Tape) (i : Nat) (v : Bool) := replace (passes x 4) (i+71) v

def relay (x : Tape) (i : Nat) (v : Bool) := steps (revise x i v) 3

theorem recover_flag (x : Tape) (i : Nat) (v : Bool) :
    passes (relay x i v) 3=revise x i v := reverse_cancel _ _

theorem state_of_two (x : Tape) (j : Nat) :
    state x (j+2) = if scan x (j+1) then hot else if scan x j then warm else cold := by
  change state x (j+1+1)=if (state x (j+1+1)).bit then hot
    else if (state x (j+1)).bit then warm else cold
  rw [state]
  cases state x (j+1) <;> cases x (j+1) <;> rfl

theorem relay_local (x : Tape) (i : Nat) (v : Bool) (k j : Nat) (h : k≤3) (a : i+77<j) :
    passes (relay x i v) k j=passes (scan x) k j := by
  obtain ⟨t,e⟩ := Nat.exists_eq_add_of_le h
  have u (y : Tape) : steps (passes y 3) t=passes y k := by
    rw [e,passes_add,cancel]
  have f := u (relay x i v)
  rw [recover_flag] at f
  rw [← f,← u (scan x)]
  exact local_steps _ _ (fun m _ _ => by rw [revise,replace,if_neg (by omega)];rfl)

theorem relay_state (x : Tape) (i : Nat) (v : Bool) (k j : Nat) (h : k<3) (a : i+79<j) :
    state (passes (relay x i v) k) j=state (passes (scan x) k) j := by
  obtain ⟨m,b⟩ := Nat.exists_eq_add_of_le (show 2≤j by omega)
  rw [show j=m+2 by omega,state_of_two,state_of_two]
  have u (l : Nat) (w : m≤l) :
      scan (passes (relay x i v) k) l=scan (passes (scan x) k) l :=
    relay_local _ _ _ (k+1) _ (by omega) (by omega)
  rw [u _ (by omega),u _ (by omega)]

variable {x t : Tape} {d : Cell} {s : Bool} {i g : Nat}

theorem Block.default (b : Block x i g d s) :
    revise x i (d.eval s)=passes x 4 ∧ relay x i (d.eval s)=scan x := by
  have h : revise x i (d.eval s)=passes x 4 := by
    funext j
    rw [revise,replace]
    split
    · subst j;exact b.signal.1.symm
    rfl
  rw [relay,h]
  exact ⟨rfl,cancel (scan x) 3⟩

theorem Block.beyond (b : Block x i g d s) (v : Bool) :
    ∃ u,along (relay x i v) (i+stride g)=enter v u := by
  have t := b.finish v
  have a (k : Nat) (h : k<3) :
      state (passes (relay x i v) k) (i+stride g)=state (passes (scan x) k) (i+stride g) :=
    relay_state x i v k _ h (by unfold stride;omega)
  refine ⟨state (passes (relay x i v) 4) (i+stride g),?_⟩
  rw [along,cursor,recover_flag]
  have m : state (relay x i v) (i+stride g)=cold :=
    (a 0 (by decide)).trans (congrArg Five.y t)
  have n : state (scan (relay x i v)) (i+stride g)=cold :=
    (a 1 (by decide)).trans (congrArg Five.z t)
  have l : state (passes (relay x i v) 2) (i+stride g)=hot :=
    (a 2 (by decide)).trans (congrArg Five.w t)
  have y : state (revise x i v) (i+stride g)=phase v := congrArg Five.u t
  rw [m,n,l,y]
  rfl

theorem Block.restore (b : Block x i g d s) (v : Bool)
    (a : Loop.drop x (i+stride g)=Loop.back cold t) :
    Loop.drop (relay x i v) (i+stride g)=t := by
  have w : state x (i+stride g)=cold := congrArg Five.x (b.finish v)
  have z := Loop.suffix w a
  funext j
  exact (relay_local _ _ _ 0 (i+stride g+j) (by decide)
    (by unfold stride;omega)).trans (congrFun z j)

end Rule30.Twin.Dual.Chain
