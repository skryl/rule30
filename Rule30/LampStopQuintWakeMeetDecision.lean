import Rule30.LampStopQuintWakeMeetGuard

/-!
The two-instruction program can be given an all-time stationary
yes/no signal through one column. The comparator instruction uses
XOR on the complement of the first result, so all outcomes share
a high first register bit. Both instruction words are computed
from the two opcodes alone. The two input bits remain literal.
-/
namespace Rule30.LampStop.Quint.Wake.Meet.Filter
open Grid.Revisit.ClockRail
open HiddenTile (Strip)
open Ruler (frame)
open HiddenTile.Restart (under realized)
set_option Elab.async false
set_option maxHeartbeats 22000000
set_option maxRecDepth 20000

variable {x y : Row} {b c : Bool} {i : Index} {m t r : Nat} {j : Int}
open HiddenTile.Restart (Past Bar)
open Act (Op eval)
variable {k : Nat}

def initial (f g : Op) : Op := if g=9 then ⟨15-f.val,by omega⟩ else f
def finalOp (g : Op) : Op := if g=9 then 6 else g

theorem applyOps (f g : Op) (b c : Bool) :
    first (finalOp g) b=true ∧
    second (finalOp g) b (eval (initial f g) b c)=eval g b (eval f b c) := by
  by_cases a : g=9
  · subst g;revert f b c;decide +kernel
  simp [first,second,initial,finalOp,a]

def cpu (m k : Nat) (f g : Op) (b c : Bool) :=
  close (finish m+180*k) (Meet.board m k (initial f g) (finalOp g) b c)

theorem delivers (h : 19≤m) (f g : Op) (b c : Bool) (l : 5*finish m+16≤60*k) :
    AtPort (Meet.board m k (initial f g) (finalOp g) b c) (finish m+180*k)
      (eval g b (eval f b c)) := by
  have w := ready h (initial f g) (finalOp g) b c l
  rw [(applyOps f g b c).1,(applyOps f g b c).2] at w
  exact present w

theorem signal (h : 19≤m) (f g : Op) (b c : Bool) (l : 5*finish m+16≤60*k) :
    rings (cpu m k f g b c) ↔ eval g b (eval f b c)=true :=
  (delivers h f g b c l).signal

theorem support (m k : Nat) (f g : Op) (b c : Bool) :
    let x := cpu m k f g b c
    x (pin m k+9)=b ∧ x (pin m k+20)=c ∧
    ∀j,j≠pin m k+9 → j≠pin m k+20 → x j=cpu m k f g false false j := by
  obtain ⟨q,e,l⟩ := literals m k (initial f g) (finalOp g) b c
  refine ⟨?_,?_,?_⟩
  · rw [cpu,close,if_neg (by unfold pin origin shift;omega)]
    exact q
  · rw [cpu,close,if_neg (by unfold pin origin shift;omega)]
    exact e
  intro j u v
  rw [cpu,cpu,close,close,l _ u v]

theorem tails (h : 19≤m) (f g : Op) (b c : Bool) (l : 5*finish m+16≤60*k) :
    Past (cpu m k f g b c) (-4*↑(cutoff (finish m+180*k))) ∧
    ∀j,pin m k+1100≤j → cpu m k f g b c j=stock 0 j := by
  refine ⟨exterior _ _,?_⟩
  intro j u
  rw [cpu,close,if_neg (by unfold pin shift origin at u;omega)]
  exact Meet.exterior h _ _ _ _ l (.inr u)

theorem launches (h : 19≤m) (f g : Op) (b c : Bool) (l : 5*finish m+16≤60*k)
    (q : eval g b (eval f b c)=true) :
    hit (fun t => run (cpu m k f g b c) t 0) (finish m+180*k+172) := by
  have z := delivers h f g b c l
  rw [q] at z
  exact z.accept

end Rule30.LampStop.Quint.Wake.Meet.Filter
