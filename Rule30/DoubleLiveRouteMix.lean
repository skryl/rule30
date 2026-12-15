import Rule30.DoubleLiveRouteMixObserve

/-!
End-to-end physical queries for any finite mixed quotient program.
The unary input length fixes the capacity. The observer reads both
program and data from the orbit and samples the literal halt word
only for the selected control line. There is no claim that unselected
headers are silent.
-/
namespace Rule30.Two.Mix
open Quotient Double.Live

variable {count m n t r x : Nat} {p : Program (Fin count)} {z : Row}

def load (p : Program (Fin count)) (v : List Bool) := board p v.length (v.count true) 0
def encoder (p : Program (Fin count)) := encoding (load p)

theorem prepare (p : Program (Fin count)) (b : n≤m) :
    Ready p m n ((encoder p).row (Halve.input m n)) := by
  have a : load p (Halve.input m n)=board p m n 0 := by
    simp [load,Halve.input,List.count_replicate,show n+(m-n)=m by omega]
  rw [encoder,encoded,a]
  exact ⟨fits_seed _ _ _,b⟩

theorem correct (a : Mixed p) (b : n≤m) (q : Fin count) :
    Halts (step (code p)) (stopped (code p)) (start (q,n)) ↔
      sampled m ((encoder p).row (Halve.input m n)) q :=
  (prepare p b).correct a q

theorem x_stride (count m t r i : Nat) :
    xTime count m t r i+128≤xTime count m t r (i+1) := by
  have h := positive m r
  unfold xTime tick slot
  rw [Nat.mul_succ (unit m r)]
  omega

theorem y_stride (count m t r d rem i : Nat) :
    yTime count m t r d rem i+128≤yTime count m t r d rem (i+1) := by
  have h := Nat.mul_pos (positive m r) (show 0<d+1 by omega)
  unfold yTime tick slot
  rw [Nat.mul_succ (d+1) i,← Nat.add_assoc rem,Nat.mul_add (unit m r) (rem+_)]
  omega

theorem header_before (m t r : Nat) (q : Fin count) :
    launch m t q+(128*(count+1)+122)<xTime count m t r 0 := by
  have e := Nat.mul_le_mul_left (count+2) (show q.val+1≤count from q.isLt)
  rw [Nat.mul_succ] at e
  unfold launch head xTime tick slot headers
  rw [Nat.mul_zero];omega

theorem At.gap (w : At m n x r) (count t d : Nat) :
    xTime count m t r x+(128*offset r d+58)<yTime count m t r d (x%(d+1)) 0 ∧
    yTime count m t r d (x%(d+1)) (x/(d+1))<128*base count m (t+1) := by
  have l := w.in_range d
  have g := room w.fit
  unfold xTime yTime tick slot
  rw [Nat.mod_add_div,w.amount,base,base,Nat.mul_succ (period count m) t]
  unfold period
  simp only [Bool.false_eq_true,if_false,if_true,Nat.mul_zero,Nat.add_zero]
  omega

/-- One macro with all its physical fields. The decoded instruction
accesses the actual source state. The branch bit is the divisibility
test, its selected label is live, and both scans cover every source
test at the correct intermediate counter values. -/
theorem Ready.command (b : Ready p m n z) (a : Mixed p) (g : t<horizon count m)
    (q : Fin count) (u : Order (Fin count)) (h : p q=some u) (w : At m n x r) :
    let v := run z (launch m t q)
    let ok := branch r u.d (run z (xTime count m t r x))
    let target := choose q v ok
    decode q v=some u ∧ ok=u.accept x ∧ target=(next p (q,x)).1 ∧
    Mix.scratch count m t r u.d (x%(u.d+1)) z=x/(u.d+1) ∧
    Runs p (start (q,x)) (u.cost x) (start (target,(next p (q,x)).2)) ∧
    (∀ i≤x, Scale.Stripes.positive (run z (xTime count m t r i))=decide (0<x-i)) ∧
    (∀ i≤x/(u.d+1), Scale.Stripes.positive
      (run z (yTime count m t r u.d (x%(u.d+1)) i))=decide (0<x/(u.d+1)-i)) := by
  dsimp only
  rw [xTime,w.amount,b.decoded a g,h,b.dispatch a g h w,b.choice a g h w,b.scratch g w]
  refine ⟨rfl,rfl,rfl,rfl,?_,fun _ l => b.x_test g w l,fun _ l => b.y_test g w _ l⟩
  rw [Prod.eta]
  simp only [next,h]
  exact execute h x

end Rule30.Two.Mix
