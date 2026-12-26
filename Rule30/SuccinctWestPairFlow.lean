import Rule30.SuccinctWestPairExtra

/-! Transport of two free input bits behind the pair. All statements
hold for arbitrary initial material still farther west. -/
namespace Rule30.Succinct.West.Wave.Pair
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
open Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 2100000
attribute [local irreducible] Rule30.run

def Slot (x : Row) (o : Int) (a b : Nat) :=
  View x o a ∧ ∀i : Nat,i<2 → x (o-2+↑i)=b.testBit i
variable {x : Row} {o : Int} {a p : Nat} {u v b z : Bool}

theorem cover (h : Slot x o a p) (i : Nat) (l : i<1085) :
    (extend a p).testBit i=x (o-2+↑i) := by
  by_cases e : i<2
  · have t := join_left (L:=1) (j:=0) (x:=p) (y:=pulse a) (by decide) e
    simpa only [bit,Nat.one_mul,Nat.add_zero,extend,h.2 i e] using t
  have t := join_right (L:=1) (j:=0) (x:=p) (y:=pulse a) (n:=2) (i:=i) (by omega)
  simp only [bit,Nat.one_mul,Nat.add_zero] at t
  rw [extend,t,covers h.1 _ (by omega),show o+↑(i-2:Nat)=o-2+↑i by omega]

theorem strip (h : Slot x o a p) (t : Nat) (l : t≤536) (i : Nat) (q : i<2) :
    run x t (o+↑t-2+↑i)=(carry a p t).testBit i := by
  rw [carry,show 4=2^2 by decide,Nat.testBit_mod_two_pow,decide_eq_true q,Bool.true_and,
    clock x _ _ _ (cover h) t i (by omega)]
  congr 1
  omega

theorem returnSlot (h : Slot x o (seed u v) (register b z)) :
    Slot (run x 8576) (o+8576) (seed u v) (register b z) := by
  have f (j : Nat) (l : j≤16) :
      Slot (run x (536*j)) (o+↑(536*j:Nat)) (code u v j) (route u v (register b z) j) := by
    induction j with
    | zero =>
      rw [Nat.mul_zero,Rule30.run,Int.natCast_zero,Int.add_zero,(initial u v).1]
      exact h
    | succ j ih =>
      have r := ih (by omega)
      rw [show 536*(j+1)=536*j+536 by omega,run_add,Int.natCast_add,
        ←Int.add_assoc,route]
      exact ⟨rotate r.1 (by omega),strip r 536 (by decide)⟩
  have d := f 16 (by decide)
  rw [(initial u v).2,identity] at d
  exact d

theorem cruiseSlot (h : Slot x o (seed u v) (register b z)) (k : Nat) :
    Slot (run x (8576*k)) (o+↑(8576*k:Nat)) (seed u v) (register b z) := by
  induction k with
  | zero => rw [Nat.mul_zero,Rule30.run,Int.natCast_zero,Int.add_zero];exact h
  | succ k ih =>
    have q := returnSlot ih
    rw [←run_add,show o+↑(8576*k:Nat)+8576=o+↑(8576*(k+1):Nat) by omega,
      show 8576*k+8576=8576*(k+1) by omega] at q
    exact q

theorem both {k : Nat} (h : Slot x (left k) (seed u v) (register b z)) :
    run x (date k) (-2)=(b ^^ (if z then u else !v)) ∧ run x (date k) (-1)=z := by
  have q (i : Fin 2) := (strip (cruiseSlot h k) 245 (by decide) i.val i.isLt).trans
    (intake u v b z i)
  have p := q ⟨0,by decide⟩
  have r := q ⟨1,by decide⟩
  rw [←run_add,show left k+↑(8576*k:Nat)+↑(245:Nat)=0 by unfold left date;omega] at p r
  exact ⟨p,r⟩

end Rule30.Succinct.West.Wave.Pair
