import Rule30.ForwardLoomBendQuiet

/-! Seven stationary sites at −93 through −87. Their pattern has
one earlier alias, exactly 85 ticks before the final read. -/
namespace Rule30.ForwardLoom.Bend
open HiddenTile

def Stamp (x : Row) := ∀ j : Fin 7, x (-93+↑j.val)=decide (j.val=5)
instance (x : Row) : Decidable (Stamp x) := by unfold Stamp; infer_instance

def clock (u : Int) : Row := fun i => ground ((29-u)%17).toNat (i+u-20)
def deadline (n : Nat) := date n+20

private theorem one : ∀ u : Fin 113, Stamp (clock u.val) → u.val=0 ∨ u.val=85 :=
  by decide +kernel

set_option maxHeartbeats 3000000 in
private theorem early : ∀ t : Fin 17, ∀ z : Fin 26,
    ¬Stamp (fun i => lane false t.val (i+↑z.val)) := by decide +kernel

private theorem negative : ∀ d : Fin 85,
    Stamp (clock (-↑d.val)) → clock (-↑d.val) (-4)=false := by decide +kernel

theorem finalStamp : Stamp (clock 0) ∧ clock 0 (-65)=false := by decide +kernel
theorem oldStamp : Stamp (clock 85) ∧ clock 85 (-65)=true := by decide +kernel

theorem bound (u : Nat) (h : Stamp (clock u)) : u=0 ∨ u=85 := by
  by_cases b : u<113
  · exact one ⟨u,b⟩ h
  apply False.elim
  apply early ⟨((29-(u:Int))%17).toNat,by omega⟩ ⟨(((u:Int)-20)%26).toNat,by omega⟩
  intro j
  have e := h j
  rw [clock,ground,if_neg (by omega),if_neg (by omega)] at e
  dsimp only
  rw [lane] at e
  rw [lane]
  refine Eq.trans ?_ e
  congr 1;omega

theorem late (d : Nat) (h : Stamp (clock (-↑d))) :
    clock (-↑d) (-4)=false := by
  have e (i : Int) (l : i≤ -4) : clock (-↑d) i=clock (-↑(d%85:Nat)) i := by
    simp only [clock,ground,if_pos (show i+ -↑d-20< -7 by omega),
      if_pos (show i+ -↑(d%85:Nat)-20< -7 by omega),west]
    congr 1;omega
  rw [e _ (by decide)]
  apply negative ⟨d%85,by omega⟩
  intro j
  exact (e _ (by omega)).symm.trans (h j)

theorem day (n t : Nat) (i : Int) :
    rest n t i=clock (↑(deadline n)-↑t) i := by
  rw [rest,clock,show i+((deadline n:Int)-↑t)-20=i+↑(date n)-↑t by unfold deadline;omega]
  simp only [ground,west,lane,HiddenTile.clock,
    show ((29-((deadline n:Int)-↑t))%17).toNat%17=t%17 by
      unfold deadline date Phase.transit;omega]

end Rule30.ForwardLoom.Bend
