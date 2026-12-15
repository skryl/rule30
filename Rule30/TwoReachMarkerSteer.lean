import Rule30.TwoReachMarkerEdit

/-!
Each edited job switches its actual release time to the other zero.
In the dense implementation the earlier and later readings are
separated by 195 ticks per unit of operand difference.
-/
namespace Rule30.Two.Reach.Marker.Series
open First

theorem increasing (f : Tape) {i j : Nat} (h : i≤j) : boundary f i≤boundary f j := by
  obtain ⟨u,h⟩ := longer f h
  rw [←length,←length f j,h,List.length_append]
  omega

theorem steering (a : Bool) (f : Tape) (v : Bool) (i j n : Nat) (h : i≤j)
    (g : n≤(f j).width) :
    let z := later a f v i (offset f j n)
    let b := !mode f v j
    z 7=ready b (f j).x (f j).y n ∧ (z 7=true → z 4=(!mode f v (j+1))) := by
  have p := output a f (!v) j n g
  have k : contact f i≤offset f j n := by
    have s := increasing f h
    rw [before f i] at s
    unfold offset;omega
  dsimp only
  rw [same a f v i _ k 7 (by decide),same a f v i _ k 4 (by decide),
    ←alternate f v j,←alternate f v (j+1)]
  exact p

def release (f : Tape) (j : Nat) (b : Bool) :=
  offset f j (limit b (f j).x (f j).y+1)

theorem actual (a : Bool) (f : Tape) (v : Bool) (j n : Nat) (h : n≤(f j).width) :
    sample a f v j n 7=true ↔ release f j (mode f v j)≤offset f j n := by
  rw [(output a f v j n h).1,ready,decide_eq_true_eq]
  unfold release offset duration
  omega

theorem altered (a : Bool) (f : Tape) (v : Bool) (i j n : Nat) (h : i≤j)
    (g : n≤(f j).width) :
    later a f v i (offset f j n) 7=true ↔ release f j (!mode f v j)≤offset f j n := by
  rw [(steering a f v i j n h g).1,ready,decide_eq_true_eq]
  unfold release offset duration
  omega

theorem within_job (f : Tape) (j : Nat) (b : Bool) :
    limit b (f j).x (f j).y+1≤(f j).width ∧
    release f j b<boundary f (j+1) := by
  have x := (f j).left
  have y := (f j).right
  rw [release,offset,boundary]
  unfold limit duration
  split <;> omega

theorem gap (f : Tape) (j : Nat) :
    let w := max (f j).x (f j).y-min (f j).x (f j).y
    time false (release f j true)=time false (release f j false)+195*w ∧
    site false (release f j true)=site false (release f j false)-90*(w:Int) := by
  simp only [time,site,position,release,offset,duration,limit,Bool.false_eq_true,
    if_false,if_true]
  omega

end Rule30.Two.Reach.Marker.Series
