import Rule30.HiddenTileDifferenceRewind

/-!
A tie extends the stationary stripe at tick stop+10, protecting
site −5 forever. A late pulse leaves the ordinary clock in place
long enough to give a hit at stop+16.
-/
namespace Rule30.HiddenTile.Difference
open Ruler (frame)
open Pace Pace.Piece
open Balance (launch blanks)

variable {x : Row} {w : List Bool} {k t : Nat}

theorem persistent {a : Int} {s : Nat} (even : a%2=0)
    (h : ∀ i : Int, i≤a → run x s i=decide (i%2=0)) (u : Nat) :
    ∀ i : Int, i≤a → run x (s+u) i=decide (i%2=0) := by
  induction u with
  | zero => exact h
  | succ u ih =>
    intro i hi
    rw [←Nat.add_assoc,run,step,localRule,ih (i-1) (by omega),ih i hi]
    by_cases g : i%2=0
    · rw [decide_eq_true g,decide_eq_false (show (i-1)%2≠0 by omega),Bool.true_or]
      rfl
    rw [ih (i+1) (by omega),decide_eq_false g,decide_eq_true (show (i-1)%2=0 by omega),
      decide_eq_true (show (i+1)%2=0 by omega)]
    rfl

theorem closed (e : Calibrated x k w) (l : Lower x k w.length) (h : w.count true=k) :
    ∀ i : Int, i≤ -4 → run x (stop k w.length+10) i=decide (i%2=0) := by
  intro i hi
  by_cases left : i≤ -22
  · exact persistent (a:= -22) (by decide) (initialStripe e l (by omega)) 10 i left
  have f := (tied (strip e l (by omega)) (exactTime e h)).2
  rw [←Ruler.add] at f
  have a := f (i+22).toNat (by omega)
  rw [frame,gate,show -14-↑(stop k w.length)-18+↑(i+22).toNat+↑(stop k w.length+10)=i by
    omega] at a
  have g : ∀ n : Fin 19, (0x55555:Nat).testBit n.val=decide (n.val%2=0) := by decide +kernel
  have b := g ⟨(i+22).toNat,by omega⟩
  dsimp only at b
  rw [a,b]
  by_cases p : i%2=0
  · rw [decide_eq_true p,decide_eq_true (by omega)]
  rw [decide_eq_false p,decide_eq_false (by omega)]

theorem after (x : Row) (k n t : Nat) (ht : stop k n≤t) :
    detector.fires (run x t) ↔
      Strip (frame (frame x (stop k n)) (t-stop k n)) (gate k n+3-↑(t-stop k n)) 9 mark := by
  rw [fires,←Ruler.add,Nat.add_sub_of_le ht,gate,
    show -14-↑(stop k n)+3-↑(t-stop k n)= -11-↑t by omega]

theorem silent (e : Calibrated x k w) (l : Lower x k w.length) (h : w.count true=k)
    (t : Nat) : ¬detector.fires (run x t) := by
  by_cases a : t<stop k w.length
  · exact before e (by omega) a
  by_cases b : t<stop k w.length+10
  · rw [after x k w.length t (by omega)]
    exact (tied (strip e l (by omega)) (exactTime e h)).1 _ (by omega)
  have z := persistent (a:= -4) (by decide) (closed e l h) (t-(stop k w.length+10)) (-5)
    (by decide)
  rw [Nat.add_sub_of_le (by omega : stop k w.length+10≤t)] at z
  intro f
  have q := f ⟨6,by decide⟩
  change run x t (-5)=true at q
  rw [q] at z
  exact Bool.false_ne_true z.symm

theorem lateHit (e : Calibrated x k w) (l : Lower x k w.length) (h : k<w.count true) :
    detector.fires (run x (stop k w.length+16)) := by
  rw [after x k w.length _ (by omega),Nat.add_sub_cancel_left]
  exact (late (strip e l (by omega)) (overshoot e h)).2

theorem beforeLate (e : Calibrated x k w) (l : Lower x k w.length) (h : k<w.count true)
    (ht : t<stop k w.length+16) : ¬detector.fires (run x t) := by
  by_cases a : t<stop k w.length
  · exact before e (by omega) a
  rw [after x k w.length t (by omega)]
  exact (late (strip e l (by omega)) (overshoot e h)).1 _ (by omega)

theorem beforeEarly (e : Calibrated x k w) (h : w.count true<k) (ht : t<Balance.arrival w) :
    ¬detector.fires (run x t) := by
  rw [fires]
  let m := 17*(w.count true+1)
  have seq : pathTo k w=Balance.payload w++(blanks m++(blanks (17*k-m)++(bend++blanks 10))) := by
    unfold pathTo lead Balance.part blanks
    simp only [List.append_assoc]
    rw [←List.append_assoc (List.replicate m middle),Balance.concat,
      show m+(17*k-m)=17*k by unfold m;omega]
  rw [Calibrated,seq] at e
  have size := Balance.spanOf w
  have dur := Balance.duration_of w
  unfold Balance.crossing at dur
  by_cases f : t<68+ticks (Balance.payload w)
  · obtain ⟨j,p,r,c,b,a,_⟩ := cut e t f
    apply clear c
    · rw [width_append,width_append,(Balance.plain _).1]
      unfold m launch Balance.port Balance.time at *;omega
    unfold launch Balance.port Balance.time at *;omega
  have g := e.travel
  have y := Balance.cold (Balance.strip g.1)
  have z := middleClear 0 (by decide) ⟨y,g.2⟩ (t:=t-(68+ticks (Balance.payload w)))
    (by unfold m Balance.arrival at *;omega)
  rw [←Ruler.add,Nat.add_sub_of_le (by omega : 68+ticks (Balance.payload w)≤t),
    show launch k w.length-↑(width (Balance.payload w))-10*↑m+1+2*↑(0:Nat)-
      ↑(t-(68+ticks (Balance.payload w)))= -11-↑t by
      unfold m launch Balance.port Balance.time at *;omega] at z
  exact z

end Rule30.HiddenTile.Difference
