import Rule30.BobbinLogicReturnNormalBanks

/-! The certificate checker evaluates two sets of descendants
at a time. A witness can exclude a first digit independently of every
later digit or any appended tail of the competitor. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Normal
open Action (act below)
open Energy (mass)
set_option Elab.async false
set_option maxRecDepth 12000

def descend : Tape → Tape → Tape
  | [],w => w
  | p::s,w => descend s (Exact.sendFast p w).ones

theorem descends (s w : Tape) : descend s w=below w s := by
  induction s generalizing w with
  | nil => rfl
  | cons p s ih => rw [descend,Exact.sendFast.eq,ih];rfl

def test (u : Tape) (d : Digit) : Tape → Bool
  | [] => false
  | p::s => mass (descend s (move p u)) == 0 && 0 < mass (descend s [p+d])

theorem tested {u s : Tape} {d : Digit} (t : test u d s=true) : Excludes u d := by
  cases s with
  | nil => contradiction
  | cons p s =>
    rw [test,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,descends,descends] at t
    exact ⟨p,s,t⟩

theorem fromPrefix {u v : Tape} {d : Digit} (e : Excludes (u++v) d) : Excludes u d := by
  obtain ⟨p,s,g,h⟩ := e
  refine ⟨p,s,?_,h⟩
  rw [move,List.map_append,Action.below.product,Energy.mass.join] at g
  exact Nat.eq_zero_of_add_eq_zero_right g

theorem translate (u : Tape) (i j : Digit) : move i (move j u)=move (i+j) u := by
  simp only [move,List.map_map,Function.comp_def,
    (show ∀x y z : Digit,x+(y+z)=x+y+z by decide)]

theorem relative (u : Tape) (d : Digit) (e : Excludes (move (0-d) u) 0) : Excludes u d := by
  obtain ⟨p,s,g,h⟩ := e
  rw [translate] at g
  refine ⟨p+(0-d),s,g,?_⟩
  rw [show ∀i j : Digit,i+(0-j)+j=i+0 by decide]
  exact h

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Normal
