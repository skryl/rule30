import Rule30.HiddenTileTurnLogic

/-! The common prelude can specify only the two quantities
actually entering the western cone. A differing second bit
beside a one is allowed. -/
namespace Rule30.HiddenTile.Turn
open Ruler (frame)
open Register (detector)
open Restart (ladder rewind under)

def Same (a b : Nat) := a.testBit 0=b.testBit 0 ∧
  (a.testBit 0 || a.testBit 1)=(b.testBit 0 || b.testBit 1)

def pair (x : Row) (j : Int) : Nat := (x j).toNat+2*(x (j+1)).toNat

theorem exactPair (x : Row) (j : Int) : Strip x j 2 (pair x j) := by
  intro i hi
  rcases show i=0 ∨ i=1 by omega with e|e <;>
    rw [e,pair] <;> simp only [Int.natCast_zero,Int.add_zero,Int.natCast_one] <;>
    cases x j <;> cases x (j+1) <;> decide

theorem samePair {a b : Nat} (h : Same a b) (y : Nat → Bool) (i : Nat) :
    ladder a y (i+1)=ladder b y (i+1) := by
  induction i with
  | zero =>
    simp only [ladder,Station.prepend]
    rw [h.2,h.1]
  | succ i ih => rw [ladder,ih];rfl

theorem agreement {c f : Nat → Nat} {d t : Nat} (g : ∀ i<d, Same (c (t+i)) (f (t+i)))
    (y : Nat → Bool) : rewind c t d y=rewind f t d y := by
  induction d generalizing t with
  | zero => rfl
  | succ d ih =>
    have q := g 0 (by omega)
    rw [Nat.add_zero] at q
    have u := ih (t:=t+1) (by intro i hi;rw [show t+1+i=t+(i+1) by omega];exact g _ (by omega))
    funext i
    rw [rewind,rewind,u]
    dsimp only
    rw [samePair q]

theorem observe {x : Row} {c : Nat → Nat} {n d : Nat}
    (p : ∀ i<port n-↑d, x i=shell n d c i)
    (g : ∀ t, t<d → Same (c t) (pair (frame x t) (port n-↑d)))
    (m : 11*(d+69)+40≤10*n) (s : Nat) :
    detector.fires (run x s) ↔
      s=report n d ∧ run x d (port n)=true := by
  let f := fun t => pair (frame x t) (port n-↑d)
  apply watch (c:=f) _ (fun _ _ => exactPair _ _) m
  intro i hi
  have a : ∀ r<d, Same (c (0+r)) (f (0+r)) := by
    intro r hr
    rw [Nat.zero_add]
    exact g _ hr
  rw [p _ hi,shell,shell,under,under,agreement a]

def second (n : Nat) : Row := fun i =>
  if i<port n-1 then under (fun _ => 0) (port n) 1 (dock n) i else false

def waitSecond (n d : Nat) (c : Nat → Nat) :=
  under c (port n) d (second n)

theorem observeSecond {x : Row} {c : Nat → Nat} {n d : Nat}
    (p : ∀ i<port n-↑d, x i=waitSecond n d c i)
    (g : ∀ t, t<d → Same (c t) (pair (frame x t) (port n-↑d)))
    (l : run x d (port n)=false) (m : 11*(d+1+69)+40≤10*n) (s : Nat) :
    detector.fires (run x s) ↔ s=report n (d+1) ∧ run x d (port n+1)=true := by
  let f := fun t => pair (frame x t) (port n-↑d)
  have a : ∀ r<d, Same (c (0+r)) (f (0+r)) := by
    intro r hr;rw [Nat.zero_add];exact g _ hr
  have q := Restart.realized (x:=x) (y:=second n) (j:=port n) (d:=d) (t:=0) (c:=f)
    (by intro i hi;rw [run,p _ hi,waitSecond,under,under,agreement a])
    (by intro r _;rw [Nat.zero_add,Int.natCast_zero,Int.sub_zero];exact exactPair _ _)
  rw [Nat.zero_add] at q
  have u := q (port n-1) (by omega)
  rw [second,if_neg (by omega)] at u
  have y : run x (d+1) (port n)=run x d (port n+1) := by
    rw [run,step,localRule,u,l];simp
  apply alarm _ m
  rw [run_add,←y]
  apply docked
  apply Restart.realized (d:=1) (t:=d) (c:=fun _ => 0)
  · intro i hi
    rw [q _ (by omega),second,if_pos (by omega)]
  intro t ht i hi
  rw [frame,show t=0 by omega]
  rcases show i=0 ∨ i=1 by omega with e|e
  · rw [e,show port n-↑(1:Nat)-↑d+↑(0:Nat)+↑(d+0)=port n-1 by omega];exact u
  rw [e,show port n-↑(1:Nat)-↑d+↑(1:Nat)+↑(d+0)=port n by omega];exact l

end Rule30.HiddenTile.Turn
