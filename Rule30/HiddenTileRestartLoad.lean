import Rule30.HiddenTileRestartInverse

/-!
To resume, reserve a second initial row y with upper edge m−11.
The loader inverts the lower part of y against the expanding stripe,
then inverts that result against the ordinary comparison clock.
Both calculations are performed once at installation.
-/
namespace Rule30.HiddenTile.Restart
open Ruler (frame)
open Balance (launch)
open Difference (stop gate board Calibrated pathTo)

def pause (m : Nat) := fun r => tone m r%4
def pulse := fun t => clock false t%4

def mouth (m : Nat) (y : Row) : Row := fun i =>
  if i<edge m then under (pause m) (↑m-11) (gap m) y i
  else Difference.target (-15-i).toNat

def plant (k : Nat) (w : List Bool) (m : Nat) (y : Row) : Row := fun i =>
  if i<gate k w.length then under pulse (-14) (stop k w.length) (mouth m y) i
  else board k w i

def Ready (x : Row) (k : Nat) (w : List Bool) (m : Nat) (y : Row) :=
  ∀ i, i<launch k w.length+234 → x i=plant k w m y i

variable {x y : Row} {k m : Nat} {w : List Bool}

theorem aligned (a : ∀ i, gate k w.length≤i → i<launch k w.length+234 → x i=board k w i) :
    Calibrated x k w := by
  have f := Difference.upper k w
  have g := Balance.strip (r:=[]) (by rw [List.append_nil];exact f.1 :
    Pace.Cold (board k w) (launch k w.length) 0 (pathTo k w++[]))
  have d := Difference.place k w
  constructor
  · apply Balance.cold
    intro i hi
    rw [a _ (by omega) (by omega)]
    exact g i hi
  intro i hi
  rw [a _ (by omega) (by omega)]
  exact f.2 i hi

theorem Ready.high (e : Ready x k w m y) : Calibrated x k w := by
  apply aligned
  intro i lo hi
  rw [e _ hi,plant,if_neg (by omega)]

theorem Ready.enter (e : Ready x k w m y) (h : k≤w.count true) :
    ∀ i, i< -14 → run x (stop k w.length) i=mouth m y i := by
  have l : ∀ i : Int, i< (-14:Int)-↑(stop k w.length) →
      run x 0 i=under pulse (-14) (stop k w.length) (mouth m y) i := by
    intro i hi
    have a := Difference.place k w
    rw [run,e _ (by unfold gate at a;omega),plant,gate,if_pos hi]
  have g := realized l (fun r hr => by
    rw [Nat.zero_add,Int.natCast_zero,Int.sub_zero]
    exact Difference.shield e.high h hr)
  rwa [Nat.zero_add] at g

theorem Ready.contact (e : Ready x k w m y) (h : k≤w.count true) :
    Strip (frame x (stop k w.length)) (gate k w.length-18) 18 Difference.seed := by
  intro i hi
  have g : ∀ i : Fin 18,
      Difference.target (17-i.val)=Difference.seed.testBit i.val := by decide +kernel
  rw [frame,gate,show -14-↑(stop k w.length)-18+↑i+↑(stop k w.length)= -32+↑i by omega,
    e.enter h _ (by omega),mouth,if_neg (by have := margins m;omega),
    show ((-15:Int)-(-32+↑i)).toNat=17-i by omega]
  exact g ⟨i,hi⟩

theorem Ready.belt (e : Ready x k w m y) (h : w.count true=k) :
    Belt x (stop k w.length) m := by
  have first : Bar x (stop k w.length) (edge m) (-22) := by
    intro i lo hi
    rw [e.enter (by omega) _ (by omega),mouth,if_neg (by omega),Difference.target]
    by_cases p : i%2=0
    · rw [decide_eq_true p,decide_eq_true (by omega)]
    rw [decide_eq_false p,decide_eq_false (by omega)]
  refine ⟨first,?_⟩
  intro i lo hi
  by_cases left : i≤ -22
  · exact first.move (by decide) 10 i lo left
  have f := (Difference.tied (e.contact (by omega)) (Difference.exactTime e.high h)).2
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

theorem Ready.restart (e : Ready x k w m y) (h : w.count true=k) :
    Matches (run x (stop k w.length+gap m)) y m := by
  have l : ∀ i : Int, i<(↑m:Int)-11-↑(gap m) →
      run x (stop k w.length) i=under (pause m) (↑m-11) (gap m) y i := by
    intro i hi
    have a : i<edge m := hi
    rw [e.enter (by omega) _ (by have := margins m;omega),mouth,if_pos a]
  exact realized l (fun r hr =>
    ((e.belt h).clock r (by omega)).trim (by decide) rfl)

theorem Ready.wait (e : Ready x k w m y) (h : w.count true=k) (g : Safe y m)
    (t : Nat) (ht : t<stop k w.length+gap m) :
    ¬Difference.detector.fires (run x t) := by
  by_cases a : t<stop k w.length
  · exact Difference.before e.high (by omega) a
  by_cases b : t<stop k w.length+10
  · rw [Difference.after x k w.length t (by omega)]
    exact (Difference.tied (e.contact (by omega)) (Difference.exactTime e.high h)).1 _ (by omega)
  exact transition (e.belt h) (e.restart h) g t (by omega) ht

theorem Ready.different (e : Ready x k w m y) (h : w.count true≠k) :
    Difference.detector.eventually x := by
  by_cases a : w.count true<k
  · exact ⟨_,Difference.earlyHit e.high a⟩
  refine ⟨stop k w.length+16,?_⟩
  rw [Difference.after x k w.length _ (by omega),Nat.add_sub_cancel_left]
  exact (Difference.late (e.contact (by omega)) (Difference.overshoot e.high (by omega))).2

end Rule30.HiddenTile.Restart
