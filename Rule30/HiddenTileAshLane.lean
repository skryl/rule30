import Rule30.TwoFiveRearm

/-! A single column beside the launch of the eastbound marker.
The leftmost excursion of the early marker crosses the column.
The late marker misses it. Both clear it permanently. -/
namespace Rule30.HiddenTile.Ash
open Two.Feedback.Five
open Rotor.Front.Pair.Compass
open Rotor.Front.Pair.Compass.DoubleTape
open Direction.Gapped (Band)
open Ruler (frame)

def head : Band := ⟨14,9043⟩

private theorem transit : ∀ t : Fin 10, ∀ j : Fin 11, j.val+t.val≤10 →
    (head.after t.val).Shows j.val (bit (81+j.val+11*t.val)) := by decide +kernel

variable {x y : Row} {t r m n : Nat} {a b i : Int}

theorem lower (g : Lane .right x t a) (h : r<10) (u : i+↑r≤a+1) :
    frame x r i=stock (t+r) i := by
  by_cases z : i<a-7
  · exact (g.right 1).2 r (by omega) i (by omega)
  let j : Fin 11 := ⟨(i-(a-9)).toNat,by omega⟩
  have e : (j.val:Int)=i-(a-9) := by dsimp only [j];omega
  have f : head.Has x (a-9) := (Leg.entry (l:=.stayRight) g).1
  have q := (f.run r).showBit (transit ⟨r,h⟩ j (by dsimp only;omega))
  rw [show a-9+↑j.val=i by omega] at q
  have l := g.1
  change (95+a+11*↑t)%101=90 at l
  dsimp only at q
  rw [q,stock]
  exact bit.same (by omega)

theorem corridor (g : Lane .right x t a) (u : i+↑r≤a+1+↑(r/10:Nat)) :
    frame x r i=stock (t+r) i := by
  have p := (g.right (r/10)).1
  have q := lower p (i:=i) (r:=r%10) (by omega) (by omega)
  rwa [←Ruler.add,show 10*(r/10)+r%10=r by omega,
    show t+10*(r/10)+r%10=t+r by omega] at q

def probe (n : Nat) := Rearm.pin n-23

theorem passed (g : Rearm.Feed x n) {q : Bool} (s : x (Rearm.pin n)=q)
    (l : Rearm.elapsed q+10≤t) (h : 201≤probe n-↑t) :
    run x t (probe n)=stock (15+t) (probe n-↑t) := by
  let u := Rearm.elapsed q
  have e : u+(t-u)=t := by unfold u;omega
  have z := Rearm.lane g s
  have v := corridor z (r:=t-u) (i:=probe n-↑t) (by
    unfold u probe Rearm.pin at *
    cases q <;> simp only [Rearm.elapsed,Rearm.offset,if_false,if_true,
      Bool.false_eq_true] at * <;> omega)
  have eq (i : Int) (hi : i≥201) : Rearm.restore x u i=frame x u i := if_neg (by omega)
  rw [Ruler.same eq _ _ h,←Ruler.add,e,show 15+Rearm.elapsed q+(t-u)=15+t by
      unfold u at *;omega,frame,Int.sub_add_cancel] at v
  exact v

end Rule30.HiddenTile.Ash
