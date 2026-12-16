import Rule30.PentaTollSwiftBootAttach

/-! At each open pickup the whole row strictly west of site 220
is uniquely specified by the program and the outgoing phase.
Use the two known boundary cells to reverse 149 moving frames. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Attach
open Rule30.HiddenTile
open Rule30.Two.Feedback hiding period
open Rule30.HiddenTile.Holly.Home (period)
open Routing.Op (LeftEq)
open Chart (Pair)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

abbrev East := Nat → Bool
def east (x : Row) : East := fun i => x (220+↑i)
def board (y : Row) (q : Bool) (u : East) : Row := fun i =>
  if i< -59 then Ring.west y (i+59)
  else if i<220 then (Eye.center q).testBit (i+59).toNat else u (i-220).toNat

theorem extract (y : Row) (q : Bool) (u : East) : east (board y q u)=u := by
  funext i
  rw [east,board,if_neg (by omega),if_neg (by omega),show ((220:Int)+↑i-220).toNat=i by omega]

variable {x z y : Row} {q : Bool}

theorem reverse (a : Eye.Edge x q) (b : Eye.Edge z q) (n : Nat) (l : n≤149)
    (h : LeftEq (Ruler.frame x n) (Ruler.frame z n)) : LeftEq x z := by
  induction n with
  | zero => rw [Ruler.origin,Ruler.origin] at h;exact h
  | succ t ih =>
    apply ih (by omega)
    have f (r : Nat) (u : r<2) : Ruler.frame x t r=Ruler.frame z t r := by
      simpa only [Int.zero_add] using (a.pair (show t<149 by omega) r u).trans
        (b.pair (show t<149 by omega) r u).symm
    have g (k : Nat) : ∀ i : Int, -↑k≤i → i<2 → Ruler.frame x t i=Ruler.frame z t i := by
      induction k with
      | zero =>
        intro i lo hi
        have e := f i.toNat (by omega)
        rwa [Int.toNat_of_nonneg (by omega)] at e
      | succ k prev =>
        intro i lo hi
        by_cases d : -↑k≤i
        · exact prev i d hi
        have eq := h i (by omega)
        rw [HiddenTile.advance,HiddenTile.advance,prev (i+1) (by omega) (by omega),
          prev (i+2) (by omega) (by omega)] at eq
        exact (show ∀u v a b : Bool,localRule u a b=localRule v a b → u=v by decide) _ _ _ _ eq
    exact fun i l => g (-i).toNat i (by omega) (by omega)

theorem recovered (g : Eye.Edge x q)
    (h : LeftEq (Ruler.frame x 149) (Eye.endTape y)) :
    LeftEq x (Ring.west y) := by
  let z : Row := fun i => if i<0 then Ring.west y i else x i
  have l : LeftEq z (Ring.west y) := fun i b => if_pos b
  have a : Eye.Edge z q := by
    intro i b
    dsimp only [z]
    rw [if_neg (by omega)]
    exact g _ b
  have r := Restart.realized (x:=z) (t:=0) (d:=149) (j:=149)
    (c:=fun i => Eye.clock (87+i)) (y:=Fir.view (Eye.endTape y) (-149))
    (by intro i u;rw [run];exact l _ (by omega))
    (by intro i u;rw [Nat.zero_add];exact a.pair u)
  have t : LeftEq (Ruler.frame z 149) (Eye.endTape y) := by
    intro i u
    rw [Ruler.frame,←Nat.zero_add 149,r _ (by omega),Fir.view]
    congr 1;omega
  exact (reverse g a 149 (Nat.le_refl _) (fun i u => (h _ u).trans (t _ u).symm)).trans l

theorem landed (g : Eye.Boarding (drift x 10270 (-4740)) y q) :
    run x 69193=board y q (east (run x 69193)) := by
  have a := g.takeoff
  have b := a.set.edge
  have c := a.receive.1
  rw [Eye.port,show 236=87+149 by decide,Ruler.add,Eye.align] at c
  rw [Eye.align] at b
  have w := recovered b c
  funext i
  rw [board]
  split
  · rename_i l
    have e := w (i+59) (by omega)
    rwa [drift,Fir.view,show (-59:Int)+(i+59)=i by omega] at e
  split
  · rename_i l
    have e := b (i+59).toNat (by omega)
    rw [drift,Fir.view] at e
    rw [show (-59:Int)+(0+↑(i+59).toNat)=i by omega] at e
    exact e.symm
  rw [east,show (220:Int)+↑(i-220).toNat=i by omega]

theorem pickup {p : Program} {s : Menu} {j : Nat} {a : Pair} (h : Ready x p s j a)
    (e : take s j=true) :
    run x 138730=board (supply p s (j+1)) ((p j).next a) (east (run x 138730)) := by
  let y := supply p s (j+1)
  have w : Carries (lead p s j) (face p s j a) ((p j).mode.second.addr a) :=
    carries _ _ _
  have b : Five.Held (run x period) (mid p s j y) ((p j).mode.second.addr a) :=
    w.round h.installed
  have f : Carries (last p s j) ((p j).mode.second.addr a) (dest p s j a) :=
    (p j).mode.second.carries (dest p s j) a
  rw [mid,if_pos e] at b
  have t := f (y:=gate (Eye.flight y)) b
  rw [dest,if_pos e] at t
  have z := egress (y:=Eye.flight y) t
  rw [more] at z
  have v := landed z
  rw [←run_add] at v
  exact v

end Rule30.Penta.Toll.Swift.Hold.Boot.Attach
