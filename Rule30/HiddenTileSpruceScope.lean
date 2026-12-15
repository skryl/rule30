import Rule30.HiddenTileSpruceScopeScan

/-! Two shorter fixed receivers for the second generated head.
The order of the horizontal band is increasing site. The running
vertical word keeps the newest sample at the low bit. -/
namespace Rule30.HiddenTile.Spruce.Scope
open Plate (sample)

def across (y : Row) := Strip y (-1068) 13 0x1af9

def history (X : Nat → Row) : Nat → Nat
  | 0 => 0
  | t+1 => pushBit (history X t) (X t (-1056))

def vertical (X : Nat → Row) (t : Nat) := history X (t+1)=0xea09
def suffix (X : Nat → Row) (t : Nat) := history X (t+1)%32768=0x6a09

def agrees (X : Nat → Row) (v : Bool) (late : Prop) (t : Nat) :=
  (across (X t) ↔ v=true ∧ t=6255) ∧ (vertical X t ↔ v=true ∧ t=6255) ∧
  (suffix X t ↔ (v=true ∧ t=6255) ∨ (late ∧ t=6888))

variable {x : Row} {d j t p n : Nat} {r : Int} {v : Bool}

theorem tap (l : t<9800) (h : Strip x (-12000+↑t) (21020-2*t) p) :
    x (-1056)=p.testBit (10944-t) := by
  rw [show (-1056:Int)= -12000+↑t+↑(10944-t:Nat) by omega,h _ (by omega)]

theorem span (l : t<9800) (h : Strip x (-12000+↑t) (21020-2*t) p) :
    across x ↔ (p>>>(10932-t))%8192=0x1af9 := by
  unfold across
  change _ ↔ (p>>>(10932-t))%2^13=0x1af9
  have f (i : Nat) (g : i<13) :
      x (-1068+↑i)=((p>>>(10932-t))%2^13).testBit i := by
    rw [Nat.testBit_mod_two_pow,decide_eq_true g,Bool.true_and,Nat.testBit_shiftRight,
      show (-1068:Int)+↑i= -12000+↑t+↑(10932-t+i:Nat) by omega,h _ (by omega)]
  constructor
  · intro a
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases g : i<13
    · rw [←f _ g,a _ g]
    rw [Nat.testBit_mod_two_pow,decide_eq_false g,Bool.false_and,
      Nat.testBit_lt_two_pow (x:=0x1af9) (Nat.lt_of_lt_of_le (show 0x1af9<2^13 by decide)
        (Nat.pow_le_pow_right (by decide) (by omega)))]
  intro e i g
  rw [f _ g,e]

theorem passage (a : r= -12000+↑d+↑j)
    (h : Strip (prior x d r t) (-12000+↑t) (21020-2*t) p) :
    Strip (prior x d r (t+1)) (-12000+↑(t+1)) (21020-2*(t+1))
      (tick (sample d j t p)) := by
  have f := Strip.next (x:=edit x d r t) (t:=0) (j:= -12000+↑t)
    (k:=21020-2*t) (p:=sample d j t p) (by rw [Ruler.origin];exact update a h)
  intro i l
  have w := f i (by omega)
  rw [Ruler.frame,run,run,show (-12000:Int)+↑t+↑i+↑(0+1:Nat)= -12000+↑(t+1)+↑i by omega] at w
  rw [later];exact w

theorem verify (a : r= -12000+↑d+↑j)
    (h : Strip (prior x d r t) (-12000+↑t) (21020-2*t) p)
    (l : t+n≤9800) (q : scan v d j n t p (history (edit x d r) t)=true) :
    ∀ u,t≤u → u<t+n → agrees (edit x d r) v (d=6255) u := by
  induction n generalizing t p with
  | zero => intro u lo hi;omega
  | succ n ih =>
    simp only [scan,Bool.and_eq_true,decide_eq_true_eq] at q
    have z := update a h
    have m : t<9800 := by omega
    have e : history (edit x d r) (t+1)=
        pushBit (history (edit x d r) t) ((sample d j t p).testBit (10944-t)) := by
      rw [history,tap m z]

    intro u lo hi
    by_cases b : u=t
    · rw [b,agrees,span m z,vertical,suffix,e]
      exact ⟨q.1.1.1,q.1.1.2,q.1.2⟩
    exact ih (passage a h) (by omega) (by rw [e];exact q.2) u (by omega) (by omega)

theorem checked {b : Bool} (a : r= -12000+↑d+↑j)
    (q : scan v d j 9800 0 (Plate.full b) 0=true) (l : t<9800) :
    agrees (edit (load b) d r) v (d=6255) t := by
  have h : Strip (prior (load b) d r 0) (-12000+↑(0:Nat)) (21020-2*0) (Plate.full b) := by
    rw [prior,if_pos (by omega),run]
    exact Plate.complete b
  exact verify a h (by decide) q t (by omega) l

end Rule30.HiddenTile.Spruce.Scope
