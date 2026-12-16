import Rule30.PentaTollSwiftRing
import Rule30.PentaTollEyeCausal

/-! Initialize directly on the last 344 ticks of an Eye turn.
The western preparation is common. One bit is site 220, and the
other selects one of two eastern patterns on sites 208 through 219.
Everything east of 220 is unrestricted. -/
namespace Rule30.Penta.Toll.Swift.Ring
open Rule30.HiddenTile
open Rule30.Two.Feedback
open Routing.Op (LeftEq)
set_option Elab.async false

def west (y : Row) :=
  Restart.under (fun i => Eye.clock (87+i)) 149 149 (Fir.view (Eye.endTape y) (-149))

theorem settle {x y : Row} {q : Bool} (g : Eye.Edge x q) (a : LeftEq x (west y)) :
    Five.Held (drift x 344 59) y (Eye.state q (x 279)) := by
  have lower : LeftEq (Ruler.frame x 149) (Eye.endTape y) := by
    have b := Restart.realized (x:=x) (t:=0) (d:=149) (j:=149)
      (c:=fun i => Eye.clock (87+i)) (y:=Fir.view (Eye.endTape y) (-149))
      (by intro i l;rw [run];exact a _ (by omega))
      (by intro i l;rw [Nat.zero_add];exact g.pair l)
    intro i l
    rw [Ruler.frame,←Nat.zero_add 149,b _ (by omega),Fir.view]
    congr 1;omega
  have h := Eye.normalize (q:=q) (b:=x 279) (x:=Ruler.frame x 149) (y:=y) lower
    ((Holly.Home.Nine.Edge.begin g.head).advance (Eye.post q (x 279))).1
  rw [frame,Eye.portFrame,more] at h
  exact h

def row (a b : Bool) : Row := fun i =>
  if i< -59 then west (Toll.supply gear 0) (i+59)
  else if i<220 then (Eye.center b).testBit (i+59).toNat
  else decide (i=220) && a

theorem read (a b : Bool) : row a b 220=a := by simp [row]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
set_option exponentiation.threshold 512 in
theorem common (a b : Bool) (i : Int) (l : i<208) : row a b i=row false false i := by
  rw [row,row]
  split
  · rfl
  rw [if_pos (by omega),if_pos (by omega)]
  have h : Eye.center b%2^267=Eye.center false%2^267 := by cases b <;> decide +kernel
  have e := congrArg (fun v : Nat => v.testBit (i+59).toNat) h
  simp only [Nat.testBit_mod_two_pow,decide_eq_true (by omega : (i+59).toNat<267),Bool.true_and] at e
  exact e

def Input (x : Row) (a b : Bool) := ∀i : Int,i<221 → x i=row a b i

variable {x : Row} {a b : Bool}

theorem Input.read (h : Input x a b) : x 220=a := (h _ (by decide)).trans (Ring.read _ _)

theorem Input.reached (h : Input x a b) : Ready (run x 344) a b := by
  have f : Eye.Edge (Fir.view x (-59)) b := by
    intro k l
    rw [Fir.view,h _ (by omega),row,if_neg (by omega),if_pos (by omega),
      show ((-59:Int)+(0+↑k)+59).toNat=k by omega]
  have q := settle (y:=Toll.supply gear 0) f (by
    intro i g
    rw [Fir.view,h _ (by omega),row,if_pos (by omega),show (-59:Int)+i+59=i by omega])
  have m (z : Row) : Fir.view (Fir.view z (-59)) 59=z := by
    funext j
    rw [Fir.view,Fir.view,←Int.add_assoc]
    simp
  rw [drift,Fir.view_run,m,Fir.view,show (-59:Int)+279=220 by decide,h.read] at q
  exact q

end Rule30.Penta.Toll.Swift.Ring
