import Rule30.TrackSpoolSpindlePassCause

/-!
A stock compiler for unequal stage lengths. For a stage occupying
w western sites and lasting t ticks, 2*t-w clear input sites
suffice to restore any desired next western strip. The stage may
read arbitrary data to their east.
-/
namespace Rule30.TrackSpool.Spindle.StripPlan
open HiddenTile (Strip)
open Ruler (frame)
set_option maxHeartbeats 4500000

structure Part where
  width : Nat
  ticks : Nat
  code : Nat
  fit : width≤2*ticks
  bound : code<2^width

abbrev Bits := Nat → Bool

def bit (p : Part) (u : Nat) (b : Bool) :=
  b ^^ (Quotient.Delay.Select.advance (2*u) p.ticks).testBit 0
def state (p : Part) (v : Bits) : Nat → Nat
  | 0 => p.code
  | n+1 => extend (state p v n) (bit p (state p v n) (v n))%2^(2*p.ticks)
def before (p : Part) (v : Bits) (n : Nat) :=
  if n<p.width then p.code.testBit (p.width-1-n)
  else bit p (state p v (n-p.width)) (v (n-p.width))

def bits : List Part → Bits
  | [] => fun _ => false
  | p::ps => before p (bits ps)
def width : List Part → Nat
  | [] => 0
  | p::ps => p.width+width ps

def Ready (x : Row) (j : Int) (ps : List Part) :=
  ∀n : Nat,n<width ps → x (j-1-↑n)=bits ps n
def Clear (x : Row) (j : Int) (p : Part) :=
  ∀i : Nat,i+p.width<2*p.ticks → x (j+↑i)=false

theorem width_append (ps qs : List Part) : width (ps++qs)=width ps+width qs := by
  induction ps with
  | nil => simp [width]
  | cons p ps ih => rw [List.cons_append,width,width,ih,Nat.add_assoc]

theorem reset (p : Part) (z : Nat) (b : Bool) :
    (Quotient.Delay.Select.advance (extend z (bit p z b)) p.ticks).testBit 0=b := by
  rw [(flip _ _ _).1,bit]
  exact (by decide : ∀a b : Bool,(a ^^ (b ^^ a))=b) _ _

variable {x : Row} {j : Int} {p : Part} {ps : List Part}

theorem Ready.first (s : Ready x j (p::ps)) :
    Strip x (j-↑p.width) p.width p.code := by
  intro i l
  rw [show j-↑p.width+↑i=j-1-↑(p.width-1-i:Nat) by omega,s _ (by rw [width];omega),
    bits,before,if_pos (by omega),show p.width-1-(p.width-1-i)=i by omega]

theorem Ready.window (s : Ready x j (p::ps)) (h : Clear x j p)
    (n : Nat) (r : n≤width ps) :
    Strip x (j-↑p.width-↑n) (2*p.ticks) (state p (bits ps) n) := by
  induction n with
  | zero =>
    rw [Int.natCast_zero,Int.sub_zero,state]
    intro i l
    by_cases d : i<p.width
    · exact s.first i d
    rw [show j-↑p.width+↑i=j+↑(i-p.width:Nat) by omega,h _ (by omega)]
    have b := congrArg (fun u : Nat => u.testBit i) (Nat.mod_eq_of_lt p.bound)
    dsimp only at b
    rw [Nat.testBit_mod_two_pow,decide_eq_false d,Bool.false_and] at b
    exact b
  | succ n ih =>
    intro i l
    rw [state,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]
    cases i with
    | zero =>
      rw [low,show j-↑p.width-↑(n+1:Nat)+↑(0:Nat)=j-1-↑(p.width+n:Nat) by omega,
        s _ (by rw [width];omega),bits,before,if_neg (by omega),Nat.add_sub_cancel_left]
    | succ i =>
      rw [high,show j-↑p.width-↑(n+1:Nat)+↑(i+1:Nat)=j-↑p.width-↑n+↑i by omega,
        ih (by omega) _ (by omega)]

theorem Ready.wide (s : Ready x j (p::ps)) (h : Clear x j p)
    (n : Nat) (r : n<width ps) :
    let z := state p (bits ps) n
    Strip x (j-↑p.width-1-↑n) (2*p.ticks+1) (extend z (bit p z (bits ps n))) := by
  intro z i l
  cases i with
  | zero =>
    rw [low,show j-↑p.width-1-↑n+↑(0:Nat)=j-1-↑(p.width+n:Nat) by omega,
      s _ (by rw [width];omega),bits,before,if_neg (by omega),Nat.add_sub_cancel_left]
  | succ i =>
    rw [high,show j-↑p.width-1-↑n+↑(i+1:Nat)=j-↑p.width-↑n+↑i by omega]
    exact s.window h n (by omega) i (by omega)

theorem Ready.again (s : Ready x j (p::ps)) (h : Clear x j p) :
    Ready (frame x p.ticks) (j-↑p.width) ps := by
  intro n r
  have g := (Quotient.Delay.Select.steps (s.wide h n r) p.ticks) 0 (by omega)
  rw [reset,Int.natCast_zero,Int.add_zero] at g
  exact g

end Rule30.TrackSpool.Spindle.StripPlan
