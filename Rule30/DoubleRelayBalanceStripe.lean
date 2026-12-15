import Rule30.DoubleRelayBalanceDock

/-!
The exact zero calibration. In thirteen ticks the lower half of
the signed origin and the eastern marker make a stationary alternating
half-line all the way through the detector. A first mismatch to the
west is then a literal one-site report, propagating at speed one.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Balance
open Ruler Packet Plan.Packed

def alarm : Detector := ⟨12,[false,false,true,false,true],by decide⟩
def Stripe (x : Row) := ∀ j≤16, x j=ink j
def ideal (x : Row) : Row := fun j => if j<0 then basis j else x j

variable {x u : Row}

private theorem tick (x : Row) (j : Int) (l : x (j-1)=ink (j-1)) (s : x j=ink j)
    (t : j%2≠0 → x (j+1)=ink (j+1)) : Rule30.step x j=ink j := by
  rw [Rule30.step,l,s]
  by_cases e : j%2=0
  · rw [ink,ink,decide_eq_true e,decide_eq_false (by omega)]
    cases x (j+1) <;> rfl
  rw [t e,ink,ink,ink,decide_eq_false e,decide_eq_true (by omega),decide_eq_true (by omega)]
  rfl

theorem fixed (t : Nat) : run ink t=ink := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,ih]
    exact funext (fun j => tick _ j rfl rfl (fun _ => rfl))

theorem Stripe.next (h : Stripe x) : Stripe (Rule30.step x) := by
  intro j hj
  exact tick _ _ (h _ (by omega)) (h _ hj) (fun _ => h _ (by omega))

theorem Stripe.many (h : Stripe x) (t : Nat) : Stripe (run x t) := by
  induction t with
  | zero => exact h
  | succ _ ih => exact ih.next

theorem Stripe.quiet (h : Stripe x) : ¬alarm.fires x := by
  intro v
  have p : x 12=false := v ⟨0,by decide⟩
  rw [h _ (by decide)] at p
  exact Bool.noConfusion p

private theorem near (h : Dock x basis 0) :
    Has (run x 13) (-48) 65 0x15555555555555555 := by
  have a : Has x (-61) 26 0x2aaaaaa := by
    intro i hi
    rw [h.input _ (by omega),basis,if_pos (by omega)]
    have z : ∀ i : Fin 26, Nat.testBit 0x2aaaaaa i.val=ink (-61+i.val) := by decide +kernel
    exact z ⟨i,hi⟩
  have b : Has x (-35) 55 body := by
    intro i hi
    rw [h.input _ (by omega),basis,if_neg (by omega),show ((-35:Int)+↑i+35).toNat=i by omega]
  have c : Has x (20:Int) 48 Contact.shard := h.packet
  have d := a.append (b.append c)
  exact (d.after (m:=65) 13 (by decide)).replace (by decide) (by decide +kernel)

theorem calibrated (h : Dock x basis 0) : Stripe (run x 13) := by
  intro j hj
  by_cases p : j< -48
  · have v : run x 13 j=run ink 13 j := by
      apply light_cone
      intro k _ hi
      rw [h.input _ (by omega),basis,if_pos (by omega)]
    rw [v,fixed]
  let i : Fin 65 := ⟨(j+48).toNat,by omega⟩
  have z : ∀ i : Fin 65, Nat.testBit 0x15555555555555555 i.val=ink (-48+i.val) := by
    decide +kernel
  have q := ((near h) i.val i.isLt).symm.trans (z i)
  rwa [show (-48:Int)+i.val=j by simp only [i];omega] at q

theorem Dock.ideal (h : Dock x u 0) : Dock (Balance.ideal x) basis 0 := by
  constructor
  · exact upper
  · intro j hj
    change j<20 at hj
    rw [Balance.ideal]
    split
    · rfl
    rw [h.input _ hj,h.header _ (by omega),upper _ (by omega)]
  intro i hi
  rw [Balance.ideal,if_neg (by unfold Contact.aim;omega),h.packet _ hi]

theorem Dock.diff (h : Dock x u 0) {i : Nat} (p : Rightmost u basis (loc i)) :
    Rightmost x (Balance.ideal x) (loc i) := by
  constructor
  · rw [h.input _ (by unfold loc;omega),Balance.ideal,if_pos (by unfold loc;omega)]
    exact p.1
  intro j hj
  rw [Balance.ideal]
  split
  · rw [h.input _ (by omega),p.2 _ hj]
  rfl

end Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Balance
