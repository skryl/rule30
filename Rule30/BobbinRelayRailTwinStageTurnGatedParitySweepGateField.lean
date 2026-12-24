import Rule30.BobbinRelayRailTwinStageTurnGatedParitySweepGateRank

/-!
The actual chosen cells show the entire requested word on a hit, while every miss is invariant under all program substitutions.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark.Join.Gate
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- The reader is one tick past the mismatch and on its chosen ray.
Advance it four sites west at each subsequent tick. -/
def due (t q s : Nat) := date t (block q)+1+2*s
def pick (x : Row) (t q : Nat) (p : Bool) (s j : Nat) :=
  layer x (due t q s) (q+1+index s p j)

variable {n i j k s v : Nat}

theorem field (f : i<2^n) (g : j<2^n) (c : Bool) (d : Tape)
    (s v k : Nat) (p : Bool) :
    let q := mark n k
    let r := charge n k i j
    pick (row n k i j c d) (endAt r) q p s v=
      fillTrace (List.replicate (50+block q+2*s) cold ++ script r) (panel n k d)
        (q+1+index s p v) := by
  dsimp only
  let q := mark n k
  let r := charge n k i j
  have a : due (endAt r) q s=start r+(50+block q+2*s) := by
    unfold due endAt start date
    omega
  have b : 2*(50+block q+2*s)≤q+1+index s p v := by
    have z : 123≤q := deep (by omega)
    unfold block index
    omega
  have z : layer (row n k i j c d) (start r)=fillTrace (script r) (panel n k d) :=
    loaded (ample f k).2 (ample g k).1 c _ (Nat.le_refl _)
  change layer _ (due (endAt r) q s) (q+1+index s p v)=_
  rw [a,cone _ _ _ _ b,z,coldTrace,fill_append]

theorem supply (f : i<2^n) (g : j<2^n) (h : Rear.cost j≤i)
    (z : i-Rear.cost j=0) (c : Bool) (d : Tape) (l : s<k) (e : v<5) :
    let p := j != 0
    pick (row n k i j c d) (endAt (charge n k i j)) (mark n k) p s v=d (index s p v) := by
  have d0 := field f g c d s v k (j != 0)
  dsimp only at d0
  have k0 : index s (j != 0) v<10*k := by unfold index;cases j <;> simp <;> omega
  have u := delivered (invert plate (mark n k)) (mark n k+1) (timing n k) d _ _ k0
  rw [layout _ _ _ _ _ e,←timingZero z h] at u
  exact d0.trans u

theorem pass (f : i<2^n) (g : j<2^n) (c : Bool) (d : Tape)
    (t q : Nat) (a : q+10*k<mark n k) (p : Bool) (l : s<k) (e : v<5) :
    pick (row n k i j c d) t q p s v=pick (reference n k i j c) t q p s v := by
  apply (linked f g k c d).ray
  unfold index
  cases p <;> simp <;> omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark.Join.Gate
