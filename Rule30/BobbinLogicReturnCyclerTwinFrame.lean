import Rule30.BobbinLogicReturnCyclerTwinRuns

/-! Compare the two sides of the first population with the other
population empty. Both control cuts may slide. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Front
open Action (act below rep)
open Reel (ticks)
set_option Elab.async false

def back (c : Control) (n : Nat := 0) := (send 4 (Five.store n++(c.mid++c.last))).ones

def measure (active : Bool) (c : Control) := span active 4 (profile c) (back c)

variable {left : Bool} {o : Op} {r : Digit} {c v : Control}

theorem normalize (z : endpoint c=4) (n : Nat) :
    (send 4 (plan true c n 0)).ones=profile c++back c n := by
  rw [plan,send.append]
  simp only [pre,layout,ticks,rep,if_true,List.append_nil,List.append_assoc]
  unfold endpoint at z
  rw [z]
  rfl

theorem zeroes (n : Nat) : (send 4 (ticks 2 n)).ones=ticks 0 n ∧
    (send 4 (ticks 2 n)).write=4 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [ticks,rep,send.append]
    rw [show send 4 [2]=⟨4,[0]⟩ from rfl]
    exact ⟨congrArg (List.cons 0) ih.1,ih.2⟩

theorem adjustment (k : endpoint v=4) (o : Op) :
    (send 4 (plan false (adjusted true o v) 0 0)).ones=
      profile v++(ticks 0 o.add++back v) := by
  rw [plan,send.append]
  simp only [pre,adjusted,layout,midTarget,lastTarget,if_true,
    Bool.false_eq_true,if_false,show ticks 2 0=[] from rfl,
    show Five.store 0=[] from rfl,List.nil_append,List.append_nil,List.append_assoc]
  unfold endpoint at k
  rw [k,send.append 4 (ticks 2 o.add)]
  simp only [pre,(zeroes _).1,(zeroes _).2]
  rfl

theorem cutBoth (h : Check left o r c v) (e : Legal r) (j : left=false → r=0) :
    let d := residual left o r c
    let a := profile d
    let b := below (back c r.val) ((enter left r o).tail++[endpoint d])
    a++b=(send 4 (plan (!left) (adjusted left o v) 0 0)).ones := by
  have g := (h.1.sends e 0 0).2
  have t := evaluate ((corners (!left) o.scale _ _).mp h.2 0 0)
  rw [←g] at t
  have u : plan left c (25*0+r.val) 0=plan true c r.val 0 := by
    cases left
    · rw [j rfl]
      rfl
    · rw [Nat.mul_zero,Nat.zero_add]
  rw [u] at t
  have z : marker r o=4::(marker r o).tail := by rw [startMarker];rfl
  rw [z,below,normalize (point h.1),←show ∀w x,
    below w (x++[4])=(send 4 (below w x)).ones from
    fun w x => by rw [Action.below.append];rfl,
    Action.below.product,(sendAgain h.1).1,(sendAgain h.1).2] at t
  exact t

theorem rangePush (h : Check true o r c v) (e : Legal r) (a : 0<o.scale)
    (k : endpoint v=4) :
    let f := below (profile c) ((marker r o).tail++[4])
    let g := below (back c r.val) ((enter true r o).tail++[4])
    span false 4 f g=measure false v+o.add := by
  obtain ⟨i,t⟩ := sendAgain h.1
  have l := checked h a
  have p := (quiet l).1.trans k
  have b := cutBoth h e (by intro v;contradiction)
  dsimp only at b
  rw [p,Bool.not_true,adjustment k] at b
  rw [p,k,Bool.not_true] at l
  dsimp only
  rw [t,invariant l b,countDeposit]
  rfl

theorem rangePop (h : Check false (Turing.pop false) 0 c v) (k : endpoint v=4) :
    let p := endpoint (residual false (Turing.pop false) 0 c)
    let f := below (profile c) (full false 0)
    let g := below (back c) (required false 0++[p])
    span true p f g=measure true v := by
  have a := checked h (show 0<1 by decide)
  have b := cutBoth h (by decide) (by decide)
  dsimp only at b
  rw [k] at a
  change _=(send 4 (plan true v 0 0)).ones at b
  rw [normalize k] at b
  have z := invariant a b
  rw [←(sendAgain h.1).2] at z
  exact z

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Front
