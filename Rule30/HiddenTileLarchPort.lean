import Rule30.HiddenTileYewVeto

/-! Both upper input sites of the seven-tick lookup may vary.
Their OR supplies the logical selector. A late covered arm is
therefore free to execute actual zero jobs before release. -/
namespace Rule30.HiddenTile.Larch
open Difference.Pivot.Port (Card paint tone)
open Ruler (frame)
open Pace (roll)
open Fir (view)
open Restart (under realized)

def word (c : Card) (a b : Bool) := 2^13*Birch.pair a b+c.bits
def Port (x : Row) (c : Card) (y : Row) := ∀i< -1,x i=paint 0 c y i
def jack (x : Row) := x (-1) || x 0

variable {x y : Row} {c : Card}

theorem valid (c : Card) (a b : Bool) :
    c.bits<2^13 ∧
    (∀t : Fin 7,roll (word c a b) t.val%4=tone t.val) ∧
    (roll (word c a b) 7).testBit 0=c.use (a || b) := by
  obtain ⟨e,f⟩ := c
  cases e <;> cases f <;> cases a <;> cases b <;> decide +kernel

theorem Port.path (h : Port x c y) (t : Nat) :
    Strip (frame x t) (-14) (15-2*t) (roll (word c (x (-1)) (x 0)) t) := by
  induction t with
  | zero =>
    have u : Strip x (-14) 13 c.bits := by
      intro i l
      rw [h _ (by omega),paint,if_neg (by omega),show (-14+↑i-(0-14):Int).toNat=i by omega]
    have v : Strip x (-1) 2 (Birch.pair (x (-1)) (x 0)) := by
      intro i l
      rcases show i=0 ∨ i=1 by omega with rfl|rfl
      · rw [Int.natCast_zero,Int.add_zero]
        exact (show ∀a b : Bool,a=(Birch.pair a b).testBit 0 by decide) _ _
      rw [show (-1:Int)+↑(1:Nat)=0 by omega]
      exact (show ∀a b : Bool,b=(Birch.pair a b).testBit 1 by decide) _ _
    rw [Ruler.origin,roll]
    exact Pace.join (j:= -1) (l:=13) u v (valid c false false).1
  | succ t ih =>
    rw [roll,show 15-2*(t+1)=15-2*t-2 by omega]
    exact ih.next

theorem Port.use (h : Port x c y) :
    run x 7 (-7)=c.use (jack x) ∧ ∀i< -7,run x 7 i=y i := by
  have a := valid c (x (-1)) (x 0)
  constructor
  · have u := h.path 7 0 (by decide)
    rw [frame,show (-14:Int)+↑(0:Nat)+↑(7:Nat)= -7 by omega,a.2.2] at u
    exact u
  apply realized (t:=0) (d:=7) (c:=tone)
  · intro i l
    rw [run,h _ (by omega),paint,if_pos (by omega),show (0:Int)-7= -7 by omega]
  intro t ht
  rw [Nat.zero_add]
  exact (h.path _).trim (by omega) (a.2.1 ⟨t,ht⟩)

end Rule30.HiddenTile.Larch
