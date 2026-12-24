import Rule30.CouplerStripeDuplexCompare
import Rule30.CouplerStripeDuplexRay

/-! The first high at the tap, three-way command, physical delay
and spacing update belong to a single unmodified orbit. This
includes the alternating enclosure and the unlimited empty carrier. -/
namespace Rule30.WriteChain.Duplex
open Strip Halo
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

structure Action (x : Row) (k : Nat) (s : Bits) : Prop where
  report : Report x (date k)
  decode : read x (date k)=s
  atHead : Ready (run x (date k)) (head k) s
  wait : Wait (run x (date k)) (head k) (delay s)
  second : run x (date k+4) (↑(date k)+8)=(!s.2)
  both : run x (date k+6) (↑(date k)+8)=(!value s)
  rearmed : value s=true → Mark (run x (date k+6)) (head k) false false

variable {p : Code} {k n : Nat}

theorem First.action (h : First p k) {x : Row}
    (e : Near x (wire p) (origin k+14)) : Action x k (p k) := by
  have a := h.loaded e
  obtain ⟨r,u⟩ := contact a
  obtain ⟨f,g,w⟩ := u.transfer h.live
  rw [show (2:Int)*↑(head k)+2=↑(date k)+8 by unfold head date;omega] at f g
  rw [←run_add] at f g w
  exact ⟨r,decode a h.positive h.live,u,u.release,f,g,w⟩

theorem First.finite (h : First p k) (l : k≤n) :
    Action (plant p n) k (p k) := h.action fun _ u =>
  planted _ _ _ (by unfold cap;unfold origin at u;omega)

theorem First.open (h : First p k) : Action (wire p) k (p k) :=
  h.action (fun _ _ => rfl)

theorem First.widths (h : First p k) (l : k≤n) :
    let x := plant p n
    let t := date k
    Span (run x t) (cap n-8) ∧
      (Span (run x (t+4)) (cap n-4) ↔ (p k).2=true) ∧
      (Span (run x (t+6)) (cap n-2) ↔ value (p k)=true) := by
  have g := (h.finite l).atHead.spacing h.live ((started p n).1.future (date k))
    (n:=cap n-8) (by unfold head date cap;omega)
  rw [←run_add,←run_add,show cap n-8+4=cap n-4 by unfold cap;omega,
    show cap n-8+6=cap n-2 by unfold cap;omega] at g
  exact g

end Rule30.WriteChain.Duplex
