import Rule30.TwoColumnTransferMass

/-! A uniform halting bound at six labels, and for arbitrary tables
with at most one usable increment of each register. -/
namespace Rule30.Two.Column.Path.Transfer
open Reach
open Ray (Table Label State)
open Route (swapped exchange)
variable {m : Nat} {p : Table m} {s : State m} {h b i t : Nat} {q r : Label m}
variable {k j n d T : Nat}

variable {v : State m} {z : Label m}

theorem limit (u : First.atStep p s h) (v : covers s b) (a : pair p) :
    h<Height.deadline m (b*2+25) := by
  apply Nat.lt_of_not_ge
  intro g
  obtain ⟨q,r,d,f⟩ := fast u v a g
  obtain ⟨x,y⟩ := v
  obtain ⟨n,e,i,j⟩ := Height.simultaneous u (b:=b*2+25) ⟨by omega,by omega⟩ g
  have z := ceiling d f u e
  unfold mass at z
  omega

theorem bounded (p : Table m) (s : State m) (v : covers s b) (a : pair p) :
    decides p s (Height.deadline m (b*2+25))=true ↔ Halts (step p) (stopped p) s := by
  rw [decides,List.any_eq_true]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨i,_,e⟩
    exact ⟨i,e⟩
  rintro ⟨i,u⟩
  obtain ⟨j,_,w⟩ := (First.early p s i).mpr ⟨i,Nat.le_refl _,u⟩
  exact ⟨j,List.mem_range.mpr (limit w v a),w.1⟩

theorem complete_six (q : Label m) (b : Nat) (e : m+1≤6) : complete q b (cutoff m b) := by
  intro p s _ v h u
  apply Nat.lt_of_not_ge
  intro g
  have := limit u v (six u v g e).1
  unfold cutoff at g
  omega

def cap (b : Nat) := 6*((14*b+175)*(14*b+175))

theorem concrete (b : Nat) : cutoff 5 b=cap b := by
  unfold cutoff Blind.deadline Blind.stages Blind.budget Blind.rangeX Blind.rangeY
    Height.stages Height.deadline Height.width cap
  change max (max (6*(14*b)) (6*(b+6*(b+6))*(b+6)+6*(b+6*(b+6)+6+1)))
    (6*((b*2+25+6*(b*2+25))*(b*2+25+6*(b*2+25))))=_
  rw [show b*2+25+6*(b*2+25)=14*b+175 by omega]
  apply Nat.max_eq_right
  have t := Nat.mul_le_mul (show b+6*(b+6)≤14*b+175 by omega) (show b+6≤14*b+174 by omega)
  have l := Nat.mul_le_mul (show b+6*(b+6)≤14*b+175 by omega) (show 6≤14*b+174 by omega)
  rw [Nat.mul_succ (14*b+175) (14*b+174),← Nat.mul_assoc]
  rw [Nat.mul_assoc 6 (b+6*(b+6)) (b+6)]
  omega

theorem all_six (q : Label 5) (b : Nat) : complete q b (cap b) := by
  rw [←concrete]
  exact complete_six q b (by decide)

end Rule30.Two.Column.Path.Transfer
