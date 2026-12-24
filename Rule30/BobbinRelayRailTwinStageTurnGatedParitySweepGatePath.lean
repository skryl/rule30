import Rule30.BobbinRelayRailTwinStageTurnGatedParitySweepGateField

/-!
All data branches share the complete first detector and selected ray. The slots can then be observed from one bounded-speed path.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark.Join.Gate
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def Selected (x : Row) (t q : Nat) (p c : Bool) :=
  Head.Front x (-951) t p c ∧
  Return x t (cursor x t) (Head.waitTicks p c) ∧
  (∃i,i<5 ∧ ray (block q)+i=q ∧ Caught x t (cursor x t) p (block q) i) ∧
  (reader x (date t (block q)+1)).1=site (date t (block q)+1) q

variable {n i j k q : Nat}

theorem selected (f : i<2^n) (g : j<2^n) (c : Bool) (d : Tape)
    (a : 123≤q) (l : q≤mark n k)
    (z : Split (layer (reference n k i j c) (start (charge n k i j)))
       (cycle (j != 0).toNat) q) :
    Selected (row n k i j c d) (endAt (charge n k i j)) q (j != 0) c := by
  have r := linked f g k c d
  have u : Contrast.Starts (row n k i j c d) (charge n k i j) c :=
    entry (ample f k).2 (ample g k).1 c (Nat.le_trans a l) r
  unfold Contrast.Starts charge at u
  rw [Sweep.low] at u
  let v := (q-123)%5
  have b : ray (block q)+v=q := by unfold ray block v;omega
  have e : v<5 := by unfold v;omega
  have h := throughSplit r l z
  rw [←b] at h
  have w := Join.caught (r:=charge n k i j) h e
  unfold charge at w
  rw [←u.2.1] at w
  refine ⟨u.1,u.2.2,⟨v,e,b,w⟩,?_⟩
  unfold charge
  rw [ride u.1 w.1 u.2.1 (by omega),b]

/-- Continue four sites west per tick from the selected ray. -/
def station (x : Row) (t q s : Nat) :=
  (reader x (date t (block q)+1)).1-8*(s : Int)

def reply (x : Row) (t q : Nat) (p : Bool) (s : Nat) :=
  layer x (due t q s+2) (q+1+index s p 4)

theorem localView {x : Row} {t : Nat} {p c : Bool} (a : Selected x t q p c) (s : Nat) :
    (∀v,pick x t q p s v=
      Rule30.run x (due t q s) (station x t q s-1-5*↑p.toNat-↑v)) ∧
    reply x t q p s=
      Rule30.run x (due t q (s+1)) (station x t q (s+1)+5-5*↑p.toNat) := by
  unfold station
  rw [a.2.2.2]
  constructor
  · intro v
    unfold pick layer site index due
    congr 1
    omega
  rw [reply,layer,show due t q s+2=due t q (s+1) by unfold due;omega]
  unfold site index due
  congr 1
  omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark.Join.Gate
