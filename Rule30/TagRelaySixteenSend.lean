import Rule30.TagRelaySixteenCapture
import Rule30.HiddenTileIvyBud

/-! A moving command can be checked without prescribing the cells east
of its starting packet. Equal western continuations of length n require
only n additional cells beyond the command. -/
namespace Rule30.TagRelay.Direct
open HiddenTile
open HiddenTile.Ivy.Bud (Stored)
open Fir (view)
open Rule30.Packet (Has agree evolve)
open Plan.Packed (join update)
open Ruler (frame)

set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

def install (t w z c : Nat) (y : Row) : Row := fun k =>
  if k< -↑w then
    Restart.under (fun r => c >>> (2*r)) (↑t-↑w) t (view y (↑w-↑t)) k
  else z.testBit (k+↑w).toNat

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

variable {x y : Row} {width input extent output : Nat} {z c cert t w : Nat}

/-- A common boundary history restores the supplied western half-line. -/
theorem transmit (h : Stored x (install t w z c y) width input)
    (u : Receiver.history (join 1 w z input) c t=true)
    (v : Sixteen.Ending.check extent output t (w+width)
        (join 1 w z input) 18446744073709551615 cert=true) :
    Stored (view (run x t) (↑t-↑w)) y extent output := by
  have p : Has x (-↑w) w z := by
    intro r l
    rw [h.base _ (by omega),install,if_neg (by omega)]
    congr 1;omega
  have q : Has x (-↑w+↑w) width input := by
    rw [show -(↑w:Int)+↑w=0 by omega]
    exact h.word
  have d : Has (view x (-↑w)) 0 (w+width) (join 1 w z input) := by
    intro r l
    rw [view,Int.zero_add]
    exact (p.append q) _ l
  have g := (Sixteen.Ending.begin d).advance v
  have lower := Restart.realized (x:=x) (t:=0) (d:=t) (j:= ↑t-↑w)
    (c:=fun r => c >>> (2*r)) (y:=view y (↑w-↑t)) (by
      intro k l
      rw [run,h.base _ (by omega),install,if_pos (by omega)]) (by
      intro s l k b
      rw [Nat.zero_add,←edge u l k b,←g.2 s l k b]
      rw [frame,frame,Fir.view_run,view]
      congr 1;omega)
  constructor
  · intro k l
    rw [view,←Nat.zero_add t,lower _ (by omega),view]
    congr 1;omega
  intro r l
  rw [g.1 r l,frame,Fir.view_run,view,view]
  congr 1;omega

private theorem ladder {a b : Nat → Bool} {n : Nat} (h : ∀ i, i<n → a i=b i)
    (p j : Nat) (l : j≤n) : Restart.ladder p a j=Restart.ladder p b j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Restart.ladder,Restart.ladder,h j (by omega),ih (by omega)]

private theorem rewind {a b : Nat → Bool} {n : Nat} (h : ∀ i, i<n → a i=b i)
    (q : Nat → Nat) (s d i : Nat) (l : i<n) :
    Restart.rewind q s d a i=Restart.rewind q s d b i := by
  induction d generalizing s i with
  | zero => exact h i l
  | succ d ih =>
    rw [Restart.rewind,Restart.rewind]
    exact congrArg Prod.fst (ladder (n:=n) (fun j p => ih (s+1) j p) _ (i+1) (by omega))

theorem agrees {n : Nat} (h : ∀ j : Int,-↑n≤j → j<0 → x j=y j)
    (t w z c : Nat) (j : Int) (l : -↑(w+n:Nat)≤j) (_u : j<0) :
    install t w z c x j=install t w z c y j := by
  rw [install,install]
  split
  · rw [Restart.under,Restart.under]
    apply rewind (n:=n) _ _ _ _ _ (by omega)
    intro r p
    rw [view,view]
    exact h _ (by omega) (by omega)
  rfl

end Rule30.TagRelay.Direct
