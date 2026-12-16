import Rule30.TagRelaySixteenSend

/-! A guarded landing that uses the entire finite east light cone.
The same western edge trace restores the arbitrary continuation. -/
namespace Rule30.TagRelay.Apex.Bank.Sextet
open HiddenTile
open HiddenTile.Ivy.Bud (Stored)
open Fir (view)
open Rule30.Packet (Has agree evolve)
open Plan.Packed (join update)

private theorem edge {a c n t : Nat} (e : Receiver.history a c n=true) (l : t<n)
    (j : Nat) (p : j<2) : (evolve a t).testBit j=(c >>> (2*t)).testBit j := by
  induction n generalizing a c t with
  | zero => omega
  | succ n ih =>
    rw [Receiver.history,Bool.and_eq_true] at e
    cases t with
    | zero =>
      have z := congrArg (fun k : Nat => k.testBit j) (beq_iff_eq.mp e.1)
      simpa [evolve,Nat.testBit_and,p] using z
    | succ t =>
      rw [evolve,ih e.2 (by omega),←Nat.shiftRight_add,show 2+2*t=2*(t+1) by omega]

variable {x y : Row} {width input extent output : Nat} {z c t w : Nat}

theorem placed (h : Stored x (Direct.install t w z c y) width input) :
    Has x (-↑w) (w+width) (join 1 w z input) := by
  have p : Has x (-↑w) w z := by
    intro r l
    rw [h.base _ (by omega),Direct.install,if_neg (by omega)]
    congr 1;omega
  have q : Has x (-↑w+↑w) width input := by
    rw [show -(↑w:Int)+↑w=0 by omega]
    exact h.word
  exact p.append q

theorem transmit (h : Stored x (Direct.install t w z c y) width input)
    (u : Receiver.history (join 1 w z input) c t=true)
    (v : agree extent (evolve (join 1 w z input) t) output=true)
    (l : extent+2*t≤w+width) :
    Stored (view (run x t) (↑t-↑w)) y extent output := by
  have g := placed h
  have lower := Restart.realized (x:=x) (t:=0) (d:=t) (j:= ↑t-↑w)
    (c:=fun r => c >>> (2*r)) (y:=view y (↑w-↑t)) (by
      intro k e
      rw [run,h.base _ (by omega),Direct.install,if_pos (by omega)]) (by
      intro s e k b
      rw [Nat.zero_add,←edge u e k b,(g.after (m:=2) s (by omega)) k b]
      rw [Ruler.frame];congr 1;omega)
  constructor
  · intro k e
    rw [view,←Nat.zero_add t,lower _ (by omega),view]
    congr 1;omega
  intro r e
  rw [(Has.replace (g.after t l) (Nat.le_refl _) v) r e,view]
  congr 1;omega

end Rule30.TagRelay.Apex.Bank.Sextet
