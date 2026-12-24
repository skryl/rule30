import Rule30.BobbinRelayRailTwinStageTurnGatedCommon

/-!
A 51-ray receiver for the fifteen-tick pulse. It uses two internal phases and a fixed checkerboard west.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def stripe (p : Bool) (i : Nat) := decide (i%2=p.toNat)

def padded (w : Nat) (p : Bool) : Tape := fun i =>
  if i<51 then w.testBit i else stripe p i

def raw := padded 0x558d0faf203d5 false
def strip (p : Bool) := padded (if p then 0x20882bf5171df else 0x556ecbf5171df) p

def odd (r : Nat) := decide (r%2=1)

theorem flip (r : Nat) : odd (r+1)=(!odd r) := by
  rcases (show r%2=0 ∨ r%2=1 by omega) with h|h
  · rw [odd,odd,h,show (r+1)%2=1 by omega];rfl
  rw [odd,odd,h,show (r+1)%2=0 by omega];rfl

theorem alternating (p : Bool) (i : Nat) :
    stripe p (i+1)=(!stripe p i) ∧ stripe p (i+2)=stripe p i := by
  have a : (i+2)%2=i%2 := by omega
  unfold stripe
  rw [a]
  rcases (show i%2=0 ∨ i%2=1 by omega) with h|h
  · rw [h,show (i+1)%2=1 by omega];cases p <;> decide
  rw [h,show (i+1)%2=0 by omega];cases p <;> decide

theorem switches (p : Bool) (i : Nat) : stripe (!p) i=(!stripe p i) := by
  unfold stripe
  rcases (show i%2=0 ∨ i%2=1 by omega) with h|h <;> rw [h] <;> cases p <;> rfl

def tail (x : Tape) (k : Nat) (p : Bool) := ∀i≥k,x i=stripe p i

theorem follow {x : Tape} {p : Bool} {k : Nat} (t : tail x k p) (q : Carry) :
    tail (fill q x) (k+2) (!p) := by
  intro i h
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤i by omega)
  rw [Nat.add_comm 2 r] at *
  rw [fill,push,t _ (by omega),t _ (by omega),t _ (by omega),
    (alternating p r).1,switches,(alternating p r).2]
  cases stripe p r <;> rfl

theorem far {x : Tape} {p : Bool} {k : Nat} (t : tail x k p) (a : Trace) :
    tail (fillTrace a x) (k+2*a.length) (p ^^ odd a.length) := by
  induction a with
  | nil => simpa [fillTrace,odd] using t
  | cons c a ih =>
    rw [fillTrace,List.length_cons,flip,show k+2*(a.length+1)=k+2*a.length+2 by omega,
      show (p ^^ (!odd a.length))=(!(p ^^ odd a.length)) by cases p <;> cases odd _ <;> rfl]
    exact follow ih c

theorem outside (w : Nat) (p : Bool) : tail (padded w p) 51 p := by
  intro i h
  rw [padded,if_neg (by omega)]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity
