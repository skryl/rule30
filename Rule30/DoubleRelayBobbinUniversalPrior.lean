import Rule30.DoubleRelayBobbinUniversal

/-! The final unit instruction of a live quotient order is still a
test of the workspace counter. Thus a compiled program cannot halt
strictly before its last order boundary. -/
namespace Rule30.DoubleRelay.Bobbin.Universal
open Two Two.Quotient
set_option Elab.async false

variable {Q : Type} {p : Quotient.Program Q} {q : Q} {u : Quotient.Order Q}

theorem penultimate (h : p q=some u) (b : Bool) (x y : Nat) :
    Runs p ⟨.take q b,x,y⟩ (y*(u.rate b+2))
      ⟨.take q b,x+(u.rate b+1)*y,0⟩ := by
  induction y generalizing x with
  | zero => simp [Runs,iterateSource]
  | succ y ih =>
    have f : Runs p ⟨.take q b,x,y+1⟩ 1 ⟨credit q b (u.rate b+1),x,y⟩ := by
      simp [Runs,iterateSource,Two.step,code,h,credit]
    have g := f.then (rewards p q b (u.rate b+1) x y)
    rw [Nat.succ_mul,Nat.mul_succ (u.rate b+1) y,
      show y*(u.rate b+2)+(u.rate b+2)=1+(u.rate b+1)+y*(u.rate b+2) by omega,
      show x+((u.rate b+1)*y+(u.rate b+1))=x+(u.rate b+1)+(u.rate b+1)*y by omega]
    exact g.then (ih _)

theorem prior (h : p q=some u) (n : Nat) :
    ¬ stopped (code p) (iterateSource (Two.step (code p)) (start (q,n)) (u.cost n-1)) := by
  let k := n/(u.d+1)
  let r := n%(u.d+1)
  have a := (divide h n).then (empty h r k)
  have b := a.then (rewards p q (u.accept n) r 0 k)
  rw [Nat.zero_add] at b
  have g := b.then (penultimate h (u.accept n) r k)
  unfold Runs at g
  have e : u.cost n-1=n+k+1+r+k*(u.rate (u.accept n)+2) := by rfl
  rw [e,g]
  simp [stopped,code,h]

theorem priorCompiled [DecidableEq Q] (a : Alphabet Q) (h : p q=some u) (n : Nat) :
    ¬ stopped (table a p) (iterateSource (Two.step (table a p))
      (Quotient.initial a p (q,n)) (u.cost n-1)) := by
  obtain ⟨m,g⟩ := (closed a p).run (Quotient.entry a p (q,n)) (u.cost n-1)
  rw [table,Quotient.initial,g,Assemble.stop m]
  exact prior h n

end Rule30.DoubleRelay.Bobbin.Universal
