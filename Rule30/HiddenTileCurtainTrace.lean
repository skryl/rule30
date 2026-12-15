import Rule30.HiddenTileCurtainMark

/-!
Two histories with the same moving upper stripe and the same
terminal suffix agree on that suffix throughout the waiting
interval. One unequal next bit stays unequal on its entire ray.
A canonical history makes this a finite installation test.
-/
namespace Rule30.HiddenTile.Curtain
open Ruler (frame)
open Restart (Belt edge gap tone stripe pause under Matches)

def top (m : Nat) := (↑m:Int)-11
def Track (x : Row) (m : Nat) :=
  ∀ t : Nat, t≤gap m → Strip (frame x t) (edge m) 9 (tone m t)

def model (m : Nat) (y : Row) : Row := fun i =>
  if i<edge m then under (pause m) (top m) (gap m) y i else stripe i

variable {m t d : Nat} {x y : Row} {j : Int}

theorem belt (a : Belt x t m) : Track (run x t) m := by
  intro u hu i hi
  have e := a.clock u hu i hi
  rw [frame,show edge m-↑t+↑i+↑(t+u)=edge m+↑i+↑u by omega,run_add] at e
  exact e

theorem modeled (m : Nat) (y : Row) : Track (model m y) m := by
  have same : ∀ i≥edge m, model m y i=stripe i := by
    intro i hi
    rw [model,if_neg (by omega)]
  have b : Restart.Bar stripe 0 (edge m) (-2) := fun _ _ _ => rfl
  have h : Belt stripe 0 m :=
    ⟨fun i l r => b i l (by omega),fun i l r => b.move (by decide) 10 i l (by omega)⟩
  intro t ht i hi
  rw [Ruler.same same t _ (by omega)]
  exact belt h t ht i hi

theorem arrived (a : Track x m)
    (l : ∀ i, i<edge m → x i=under (pause m) (top m) (gap m) y i) :
    Matches (run x (gap m)) y m := by
  have z := Restart.realized (x:=x) (t:=0) (d:=gap m) (j:=top m) (y:=y) (c:=pause m)
    l (fun r hr => by
      rw [Nat.zero_add,Int.natCast_zero,Int.sub_zero]
      exact (a r (by omega)).trim (by decide) rfl)
  rwa [Nat.zero_add] at z

theorem reached (m : Nat) (y : Row) : Matches (run (model m y) (gap m)) y m :=
  arrived (modeled _ _) (by intro i hi;rw [model,if_pos hi])

theorem Track.equal (a : Track x m) (b : Track y m)
    (last : ∀ k, j≤k → k<top m → run x (gap m) k=run y (gap m) k)
    (ht : t≤gap m) (i : Int) (lo : j≤i+↑(gap m)) (hi : i<edge m+9) :
    frame x t i=frame y t i := by
  have upper (u : Nat) (hu : u≤gap m) (k : Int) (l : edge m≤k) (r : k<edge m+9) :
      frame x u k=frame y u k := by
    have f := (a u hu (k-edge m).toNat (by omega)).trans
      (b u hu (k-edge m).toNat (by omega)).symm
    rwa [show edge m+↑(k-edge m).toNat=k by omega] at f
  have back (s u : Nat) (e : u+s=gap m) :
      ∀ k, j≤k+↑(gap m) → k<edge m+9 → frame x u k=frame y u k := by
    induction s generalizing u with
    | zero =>
      intro k l r
      by_cases h : edge m≤k
      · exact upper u (by omega) _ h r
      rw [show u=gap m by omega]
      exact last _ l (by unfold edge top at *;omega)
    | succ s ih =>
      have down (n : Nat) (k : Int) (l : j≤k+↑(gap m)) (r : k<edge m+9)
          (h : edge m≤k+↑n) : frame x u k=frame y u k := by
        induction n generalizing k with
        | zero => exact upper u (by omega) _ (by omega) r
        | succ n ind =>
          by_cases high : edge m≤k
          · exact upper u (by omega) _ high r
          have f := ih (u+1) (by omega) k l r
          rw [HiddenTile.advance,HiddenTile.advance,ind (k+1) (by omega) (by omega) (by omega),
            ind (k+2) (by omega) (by omega) (by omega),localRule,localRule] at f
          generalize (frame y u (k+1) || frame y u (k+2))=v at f
          cases v <;> simpa using f
      exact fun k l r => down (edge m-k).toNat k l r (by omega)
  exact back (gap m-t) t (by omega) i lo hi

theorem Track.different (a : Track x m) (b : Track y m) (hj : j<top m)
    (last : ∀ k, j<k → k<top m → run x (gap m) k=run y (gap m) k)
    (diff : run x (gap m) j≠run y (gap m) j) (ht : t≤gap m) :
    frame x t (j-↑(gap m))≠frame y t (j-↑(gap m)) := by
  intro h
  have r : j-↑(gap m)<edge m := by unfold edge top at *;omega
  have ahead (s : Nat) (hs : t+s≤gap m) :
      frame x (t+s) (j-↑(gap m))=frame y (t+s) (j-↑(gap m)) := by
    induction s with
    | zero => exact h
    | succ s ih =>
      have e := a.equal (j:=j+1) b (fun k l => last k (by omega)) (t:=t+s) (by omega)
      rw [←Nat.add_assoc,HiddenTile.advance,HiddenTile.advance,ih (by omega),
        e _ (by omega) (by omega),e _ (by omega) (by omega)]
  have z := ahead (gap m-t) (by omega)
  rw [Nat.add_sub_of_le ht,frame,frame,Int.sub_add_cancel] at z
  exact diff z

end Rule30.HiddenTile.Curtain
