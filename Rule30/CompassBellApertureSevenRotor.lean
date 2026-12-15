import Rule30.CompassBellApertureSevenOctoControl

/-!
At a fresh front with two background periods still ahead, a single
changed cell gives another fresh front in 56 ticks. Leaving the cell
alone takes 140 ticks. Both transitions tolerate every continuation.
-/
namespace Rule30.Watched.Control.Seven.Edge.Rotor
open FeedRail

def toggle (x : Nat) := x ^^^ 2^17
def quick (x : Nat) := toggle (train 2 x)

def site (r : Nat) : Int := 15*r+18
def act (r : Nat) (b : Bool) (s : Row) := if b then flip s (site r) else s
def length (b : Bool) := if b then 56 else 140

theorem changed (x : Nat) : row (toggle x)=flip (row x) 18 := by
  funext j
  rw [flip,row,row]
  by_cases h : 1≤j
  · obtain ⟨k,rfl⟩ : ∃ k : Nat,j=1+↑k := ⟨(j-1).toNat,by omega⟩
    rw [right,right,toggle,Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases b : k=17
    · subst k;rw [if_pos (by decide)];simp
    rw [if_neg (by omega)]
    simp [b,Ne.symm b]
  rw [if_neg (by omega),left _ _ (by omega),left _ _ (by omega)]

theorem quickClip (x : Nat) : quick x%2^68=quick (x%2^38) := by
  have t : train 2 x%2^68=train 2 (x%2^38) := by
    exact Motion.combine (Motion.combine (show x%2^38=x%2^38 by rfl) 15 brick) 15 brick
  unfold quick toggle
  rw [Nat.xor_mod_two_pow,t,Nat.mod_eq_of_lt (by decide : 2^17<(2:Nat)^68)]

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

theorem verified :
    Motion.check 1 38 (fleet.contains ·) (tour 8) ⟨68,fleet.map quick⟩=true := by decide +kernel

private theorem recorded (k x : Nat) (l : Motion.legal (tour k) x=true) :
    Gap (row x) (7*k) (row (Motion.result (tour k) x)) := by
  induction k generalizing x with
  | zero => exact Gap.refl _
  | succ k ih =>
    change ((!x.testBit 0) && Motion.legal (tour k) (update x))=true at l
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp l
    rw [Nat.mul_succ,Nat.add_comm]
    have h : x.testBit 0=false := by simpa using u
    exact (pulse h).trans (ih _ v)

theorem accelerated {x : Nat} (u : Onward x) :
    ∃ y,Onward y ∧ Gap (row (quick x)) 56 (row y) := by
  have e : quick x%2^68∈fleet.map quick := by
    rw [quickClip]
    exact List.mem_map.mpr ⟨_,u,rfl⟩
  obtain ⟨l,v⟩ := Motion.sound (x:=quick x) (p:=⟨68,fleet.map quick⟩) e verified
  exact ⟨_,List.contains_iff_mem.mp v,recorded 8 _ l⟩

theorem trainPair (r x : Nat) : train r (train 2 x)=train (r+2) x := by
  rw [train,train,train,train_step,train_step]

theorem shifted (r x : Nat) :
    act r true (row (train (r+2) x))=row (train r (quick x)) := by
  rw [←trainPair,shiftTrain r,shiftTrain r,quick,changed]
  funext i
  simp only [act,if_true,flip,shift,show i-↑(15*r:Nat)=18 ↔ i=site r by unfold site;omega]

theorem command (r : Nat) (x : Nat) : row (train (r+2) x) (site r)=true := by
  rw [←trainPair,shiftTrain r,shift,
    show site r-↑(15*r:Nat)=1+↑(17:Nat) by unfold site;omega,row,right]
  have h : extend (extend x) >>>15=extend x := Motion.trim _ _ _
  have v : (extend x).testBit 2=true := Motion.bottom 15 brick x 2 (by decide)
  rw [←h,Nat.testBit_shiftRight] at v
  exact v

theorem both {x : Nat} (u : Onward x) (r : Nat) (b : Bool) :
    ∃ y, Onward y ∧ Gap (act r b (row (train (r+2) x))) (length b) (row (train r y)) := by
  cases b
  · obtain ⟨y,v,g⟩ := u.carry 2
    rw [←trainPair]
    exact ⟨y,v,transport r g⟩
  rw [shifted]
  obtain ⟨y,v,g⟩ := accelerated u
  exact ⟨y,v,transport r g⟩

end Rule30.Watched.Control.Seven.Edge.Rotor
