import Rule30.TrackSpoolSpindleWatch

/-! Correctness of the resident register for the effective Hold edge. -/
namespace Rule30.TrackSpool.Spindle.Watch
open Thread (tone eff Before Border)
open Ruler (frame)
open HiddenTile (Strip)
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

variable {x : Row} {j : Int} {p s u d : Nat}

theorem single (h : Strip x (j-34) 34 s) (l : s<2^34) (g : Border x j p) :
    Strip (frame x 1) (j-34) 34 (HiddenTile.tick (2^34*tone p+s)%2^34) := by
  let y : Row := fun i => if i<j then x i else (tone p).testBit (i-j).toNat
  have m : Strip y j 2 (tone p) := by
    intro i _
    rw [show y (j+↑i)=_ from if_neg (by omega),show (j+↑i-j).toNat=i by omega]
  have z : Border y j p := by
    obtain ⟨q,_,e⟩ := g
    have f : ∀q : Fin 4, eff q.val<4 ∧ eff (eff q.val)=eff q.val := by decide
    refine ⟨⟨tone p,by rw [←e];exact (f q).1⟩,m,?_⟩
    change eff (tone p)=tone p
    rw [←e,(f q).2]
  have a : Strip y (j-34) 34 s := by
    intro i l
    rw [show y (j-34+↑i)=_ from if_pos (by omega)]
    exact h i l
  have r := Quotient.Delay.Select.steps (HiddenTile.Pace.join a m l) 1
  have e := g.equal z
  intro i u
  have f : frame x 1 (j-34+↑i)=frame y 1 (j-34+↑i) := by
    rw [HiddenTile.advance,HiddenTile.advance,Ruler.origin,Ruler.origin,localRule,localRule,
      show y (j-34+↑i)=x (j-34+↑i) from if_pos (by omega)]
    by_cases b : j-34+↑i+1=j
    · rw [b,show j-34+↑i+2=j+1 by omega,e.2]
    rw [show y (j-34+↑i+1)=x (j-34+↑i+1) from if_pos (by omega)]
    by_cases c : j-34+↑i+2=j
    · rw [c,e.1]
    rw [show y (j-34+↑i+2)=x (j-34+↑i+2) from if_pos (by omega)]
  rw [f]
  exact r.trim (Nat.le_refl 34) rfl i u

theorem idle (h : Strip x (j-34) 34 s) (l : s<2^34)
    (g : Before x j p d) (z : u≤d) : Strip (frame x u) (j-34) 34 (layer p s u) := by
  induction u with
  | zero => rw [Ruler.origin,layer];exact h
  | succ u ih =>
    have f : layer p s u<2^34 := by
      cases u
      · exact l
      exact Nat.mod_lt _ (by decide)
    rw [Ruler.add,layer]
    exact single (ih (by omega)) f (g u (by omega))

theorem later (h : Before x j 0 d) (l : p%12=u%12) (e : u+s≤d) :
    Before (frame x u) j p s := by
  intro i r
  rw [←Ruler.add]
  have g := h (u+i) (by omega)
  unfold Border tone at g ⊢
  rwa [show (p+i)%12=(0+(u+i))%12 by omega]

end Rule30.TrackSpool.Spindle.Watch
