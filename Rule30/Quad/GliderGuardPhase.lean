import Rule30.Quad.GliderGuardLink

/-! Start the same instruction sequence at an arbitrary ray with
an initial balance of zero, one or two. The first two reads can occur
before the relevant station's nominal probe. -/
namespace Rule30.Quad.Glider.Guard
open Ruler (frame add)
open Packet Choice

theorem independent (w : Program) (q : Bool) (n : Nat) :
    state (code w) q (n+1)=state (code w) false (n+1) := by
  induction n with
  | zero =>
    rw [state,state,code,Op.card,if_pos (by decide)]
    cases q <;> rfl
  | succ n ih => rw [state,ih];rfl

theorem timing (w : Program) (q : Bool) (n : Nat) :
    count (code w) q n=count (code w) false n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [count,independent,ih];rfl

theorem upper (w : Program) (n : Nat) : count (code w) false n≤n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [count]
    cases state (code w) false (n+1) <;> simp <;> omega

theorem shifted {x : Row} {j : Int} {q : Bool} {w : Program}
    (h : Machine x j q (code w)) (n r : Nat) (small : r≤2) (e : 0≤balance w n+↑r) :
    frame x (tick n-46*r) (bus j (2*n)-29)=
      ((opcode w n).check && (balance w n+↑r==0)) := by
  by_cases a : r≤n
  · have b : n-r≤count (code w) q (2*n) := by rw [timing];unfold balance at e;omega
    have g := (h.visit (2*n) (n-r) b).change.2
    rw [←add,independent,first,timing,
      show clock (2*n)+46*(n-r)+34=tick n-46*r by unfold tick clock;omega,
      show (n-r==count (code w) false (2*n))=(balance w n+↑r==0) by
        rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq];unfold balance;omega] at g
    exact g
  have u := upper w (2*n)
  have off : (balance w n+↑r==0)=false := by
    rw [Bool.eq_false_iff];intro g;rw [beq_iff_eq] at g;unfold balance at g;omega
  let t := stamp (code w) q (2*n)
  have time : t≤tick n-46*r ∧ tick n-46*r-t≤2114 ∧ (2+(tick n-46*r-t))%46=34 := by
    rw [show t=7088*(2*n)+46*count (code w) false (2*n) by unfold t stamp;rw [timing]]
    unfold tick;omega
  have g := before (h.run (2*n)).2 _ time.2.1 time.2.2
  rw [←add,show stamp (code w) q (2*n)+(tick n-46*r-t)=tick n-46*r by unfold t at *;omega] at g
  rw [off,Bool.and_false]
  exact g

end Rule30.Quad.Glider.Guard
