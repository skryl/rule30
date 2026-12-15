import Rule30.DoubleRelayRestoreAlarm

/-!
A digit intervention can transfer the entire infinite row to an
alternative legal encoding. The two orbits differ at exactly one site
on the edit tick, even outside the checked arithmetic cones.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit
open Routing Routing.Op Packet Recurrent

def East (x u : Row) := ∀ j≥0, x j=u j

private def stem : Op := ⟨11,17,72079,9⟩
private def west (x : Row) : Row := fun i => x (i-1)
private theorem secure : stem.Safe := by constructor <;> decide +kernel

private theorem stemTime (x : Row) (d : Bool) (i : Int) :
    stem.turn (west x) i=(digit d).turn x i := by
  change run (fun j => x (j-1)) 11 (i+11-17)=run x 11 (i+11-18)
  rw [translate,show i+11-17-1=i+11-18 by omega]

variable {x u y : Row} {d q : Bool} {a k i : Nat} {e : Cut}

private theorem reverseLoad (h : LeftEq x ((digit d).load y)) :
    LeftEq (toggle x (-1)) ((digit (!d)).load y) := by
  obtain ⟨a,b⟩ := readied (safe d) h
  have c : Has x (-18) 18 (word d) := a
  have f : stem.Present (west x) := by
    intro i hi
    change i<17 at hi
    change (72079:Nat).testBit i=x (-17+i-1)
    rw [show (-17:Int)+i-1= -18+i by omega]
    exact (c.replace (m:=17) (by decide) (by cases d <;> decide) (b:=72079)) _ hi
  have w : LeftEq (west x) (west (toggle x (-1))) := by
    intro i hi
    rw [west,west,toggle,if_neg (by omega)]
  have z : (digit (!d)).Present (toggle x (-1)) := by
    have r := Recurrent.changed c 17
    rw [show (-18:Int)+↑(17:Nat)= -1 by decide,
      show word d ^^^ (1 <<< 17)=word (!d) by cases d <;> decide] at r
    exact r
  intro i hi
  have r := ready (safe (!d)) y
  apply recover (safe (!d)) (n:=(-i).toNat) z r.1 _ i (by omega) hi
  intro j _ hj
  have v := shield secure f w j hj
  rw [stemTime x d,stemTime _ (!d),b j hj] at v
  exact v.symm.trans (r.2 j hj).symm

private def localWord (d q : Bool) := Plan.Packed.join 1 18 (word d) (code q)

private theorem matchBits (d q : Bool) (e : Cut) (w : e.allowed q) :
    agree 18 (evolve (localWord d q) e.date ^^^ (1 <<< 17))
      (evolve (localWord (!d) q) e.date)=true := by
  cases e <;> cases q <;> first | exact absurd (w rfl) (by decide) | (clear w;decide +revert +kernel)

theorem digitPair (a : LeftEq x ((digit d).load y)) (b : LeftEq u ((digit (!d)).load y))
    (h : East x u) (s : Signal x q) (w : e.allowed q) :
    toggle (run x e.date) (e.date-1)=run u e.date := by
  have f : toggle x (-1)=u := by
    funext j
    by_cases hj : j<0
    · exact (reverseLoad a).trans b.symm j hj
    rw [toggle,if_neg (by omega),h j (by omega)]
  have c : Has x (-18) 18 (word d) := (readied (safe d) a).1
  have r : Has u (-18) 18 (word (!d)) := (readied (safe (!d)) b).1
  have p : Signal u q := by
    intro i hi
    rw [←h _ (by omega)]
    exact s i hi
  have v := e.bounds
  have low : Has x (-18) 28 (localWord d q) := c.append s
  have high : Has u (-18) 28 (localWord (!d) q) := r.append p
  have m := Recurrent.changed (low.after (m:=18) e.date (by omega)) 17
  rw [show (-18:Int)+e.date+↑(17:Nat)=e.date-1 by omega] at m
  have t := m.replace (m:=18) (by decide) (matchBits d q e w)
  have z := high.after (m:=18) e.date (by omega)
  funext j
  by_cases hi : j≥e.date
  · rw [toggle,if_neg (by omega)]
    apply light_cone
    intro n hn _
    exact h n (by omega)
  by_cases lo : j< -18+e.date
  · rw [toggle,if_neg (by omega),←f]
    apply light_cone
    intro n _ hn
    rw [toggle,if_neg (by omega)]
  let i := (j+18-e.date).toNat
  have bound : i<18 := by unfold i;omega
  have g := (t i bound).symm.trans (z i bound)
  rwa [show (-18:Int)+e.date+i=j by unfold i;omega] at g

theorem nextEast (a : LeftEq x ((digit d).load y)) {v : Row}
    (b : LeftEq u ((digit d).load v)) (h : East x u) : East (next x) (next u) := by
  have c : Has x (-18) 18 (word d) := (readied (safe d) a).1
  have r : Has u (-18) 18 (word d) := (readied (safe d) b).1
  intro j hj
  apply light_cone
  intro n hn _
  by_cases f : n<0
  · have l : (n+18).toNat<18 := by omega
    have g := (c _ l).symm.trans (r _ l)
    rwa [show (-18:Int)+↑(n+18).toNat=n by omega] at g
  exact h _ (by omega)

end Rule30.Two.SignedRelay.Restore.Orbit
