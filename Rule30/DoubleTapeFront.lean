import Rule30.DoubleTapeRead

/-! The new counter grows from zero without a deadline. Its hub stays
fixed, and the region below the advancing marker is independent of the
old magnitude on every intervening tick. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape
open Ruler

private theorem fresh (a b : Nat) :
    Lane .right (checkpoint (launch a b) (9*a+2)) 0 197 := by
  have h := ready (tape a) (amount b) (9*a+2)
  rw [restarted] at h
  have anchor := h.1.noKick
  have e : full false (checkpoint (seed (tape a) (amount b)) (9*a+2)) =
      checkpoint (seed (tape a) (amount b)) (9*a+2) := by
    funext j
    simp only [full,Bool.false_and,Bool.xor_false]
    split
    · rename_i lt
      have u := h.2 (-1-j).toNat
      rw [(ends a).clean, show (-1:Int)-↑(-1-j).toNat=j by omega] at u
      exact u.symm
    rfl
  rw [e] at anchor
  exact anchor

private theorem distance {x : Row} (h : Lane .right x 0 197) {k : Nat} (pos : 0<k) :
    Record k (fun j => frame x (10*(202*k-82)) (940-2020*k+j)) := by
  have l := (h.right (202*k-82)).1
  simp only [Record,gap,form,if_neg (by omega : ¬k=0)]
  refine ⟨?_,?_,?_⟩
  · intro j _ hi
    rw [l.early _ (by omega),stock,stock]
    apply bit.same
    omega
  · intro i hi
    exact (congrArg (frame x (10*(202*k-82)))
      (show (940:Int)-2020*k+(202*k-5+↑i)=197-9*↑(202*k-82:Nat)+↑i by omega)).trans
      (l.2.1.1 i hi)
  exact ⟨0,by decide,fun i hi => False.elim (Nat.not_lt_zero i hi)⟩

/-- At one fixed base for the entire return, the first magnitude is
literally in the ordinary Compass format. Growth continues after the
second register's zero has arrived. -/
theorem growing (a b k : Nat) :
    Record k (fun j => run (launch a b) (date a k) (hub a+j)) := by
  by_cases z : k=0
  · subst k
    have h := ready (tape a) (amount b) (9*a+1)
    rw [emptied] at h
    refine h.1.copy ?_
    intro j _
    rw [clock,show 820*(9*a+1)=date a 0 by unfold date;omega]
    rfl
  have h := distance (fresh a b) (k:=k) (by omega)
  refine h.copy ?_
  intro j _
  rw [after,show 820*(9*a+2)+10*(202*k-82)=date a k by unfold date;omega,
    show base (9*a+2)+(940-2020*k+j)+↑(10*(202*k-82):Nat)=hub a+j by
      unfold base hub;unfold base;omega]

/-- The region includes every physical site at or below the fixed hub
and expands east. The limit applies to a monitor even with access to
the whole growing region at every tick from the restart onwards. -/
theorem common (a b t : Nat) (j : Int) (lo : j≤hub a+69+↑(t/10:Nat)) :
    run (launch a b) (820*(9*a+2)+t) j=stock t (j-base (9*a+2)-t) := by
  have h := ((fresh a b).right (t/10+1)).2
  have v := h t (by omega) (j-base (9*a+2)-t) (by unfold hub base at *;omega)
  rw [after,Nat.zero_add,show base (9*a+2)+(j-base (9*a+2)-t)+t=j by omega] at v
  exact v

/-- Any two old magnitudes, even though their distant zero flags differ. -/
theorem isolated (a b b' t : Nat) (j : Int) (lo : j≤hub a+69+↑(t/10:Nat)) :
    run (launch a b) (820*(9*a+2)+t) j =
      run (launch a b') (820*(9*a+2)+t) j := by
  rw [common _ _ _ _ lo,common _ _ _ _ lo]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape
