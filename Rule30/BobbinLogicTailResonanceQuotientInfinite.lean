import Rule30.BobbinLogicTailResonanceQuotientProgram

/-! A program satisfying the finite renewal test cannot silently
exhaust on an infinite legal arithmetic execution. Together with
Clock.exhaust this separates both directions of the reduction. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance.Quotient.Clock
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false
set_option maxHeartbeats 1000000

theorem present {c t : Tape} {b : Bool} {m : Coefficient} {d : Nat}
    (h : Renew c b m d t 0) (n : Nat) :
    (turn (entry 0 c n)).ones≠[] := by
  obtain ⟨_,a,_⟩ := h
  change (send 0 (c++_)).ones≠[]
  rw [send.append,pre]
  intro empty
  have z := (List.append_eq_nil_iff.mp empty).1
  have r := a.1
  cases b
  · change (send 0 c).write::Action.act (send 0 c).ones (4::_)=4::2::_ at r
    rw [z,Action.none] at r
    exact (by decide : (4 : Digit)≠2) (List.cons.inj (List.cons.inj r).2).1
  · change (send 0 c).write::Action.act (send 0 c).ones (0::_)=4::3::_ at r
    rw [z,Action.none] at r
    exact (by decide : (0 : Digit)≠3) (List.cons.inj (List.cons.inj r).2).1

variable {α : Type} {f : Table α} {x : α → Tape}

def Forever (f : Table α) (a : Nat → α) (N : Nat → Nat) :=
  ∀k, ∃b n m d, N k=count n b ∧ f (a k) b=.advance m d (a (k+1)) ∧
    N (k+1)=d+Rebase.scalar m*n

theorem forever {a : Nat → α} {N : Nat → Nat}
    (h : Holds f x) (g : Forever f a N) :
    ¬∃t,line source (load (x (a 0)) (N 0)) t=[] := by
  let state := fun k => turn (entry 0 (x (a k)) (N k))
  have live (k : Nat) : (state k).ones≠[] ∧ turns (state k) 87=state (k+1) := by
    obtain ⟨b,n,m,d,w,e,u⟩ := g k
    have v := h (a k) b
    rw [e] at v
    have z : Renew (x (a k)) b (some m) d (x (a (k+1))) 0 := v
    exact ⟨present z _,by unfold state; rw [w,u,reusable z,factor]⟩
  have readAt (k : Nat) : turns (state 0) (87*k)=state k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.mul_succ,turns.add,ih,(live k).2]
  rw [Fifo.halt,setup,Depth.drop _ 1]
  rintro ⟨k,empty⟩
  change (turns (state 0) k).ones=[] at empty
  have stays (j : Nat) : (turns (state 0) (k+j)).ones=[] := by
    induction j with
    | zero => exact empty
    | succ j ih => rw [Nat.add_succ,turns,turn,ih,send.nil]
  have q := stays (86*k)
  rw [show k+86*k=87*k by omega,readAt] at q
  exact (live k).1 q

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance.Quotient.Clock
