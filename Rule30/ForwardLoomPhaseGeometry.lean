import Rule30.ForwardLoomPhaseBasis

/-! The contact age is a closed expression of chronological
length alone. Each side has the same affine scale and padding. -/
namespace Rule30.SparseTag.Tuned
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (launch)
open Focus.Path (seed)
open ForwardLoom.Duel (Layout Enough)
open Duel (address raw sense arm)

def middle (N : Nat) := (N/14-4)/2
def age (N : Nat) := ForwardLoom.Weights.strobes N (middle N) true
def ticks (N : Nat) := (seed program).P*age N
def origin (w : Bits) := shift w.length+launch 0 w
def bias (N : Nat) :=
  36+143*arm N 0+(seed program).distance (address N+1)+
    (2^(address N)-1)*(ticks N+(seed program).P*
      (shift N+ForwardLoom.Weights.inputBase N+gap))
def scale (N m : Nat) := ForwardLoom.History.index N (bias N) m
def distance (N m : Nat) := arm N (scale N m)
def geometry (N m n : Nat) : Layout program where
  east := distance N m
  west := distance N n
  address := address N
  age := age N
def plan (m n : Nat) := geometry (Duel.size m n) m n
def code := Sync.compile (fun w => geometry w.length (Duel.leftCount w) (Duel.rightCount w)) origin
def start (m n : Nat) (b : Bool) := code.row (raw m n b)

variable (m n : Nat) (b : Bool)

theorem half : middle (Duel.size m m)=m := by unfold middle Duel.size;omega

theorem even : age (Duel.size m m)=(Duel.plan m m true).age := by
  rw [age,half,ForwardLoom.Weights.age]

theorem limit : ticks (Duel.size m n)≤Duel.budget (Duel.size m n) := by
  let a := middle (Duel.size m n)
  let d := m+n-a
  have e : Duel.size a d=Duel.size m n := by dsimp [Duel.size,d,a,middle];omega
  have g := Duel.bound a d true
  rw [Layout.ticks,←ForwardLoom.Weights.age,e] at g
  exact g

theorem enough : Enough (plan m n).east (plan m n).ticks := by
  change 32*ticks (Duel.size m n)≤143*distance (Duel.size m n) m
  have h := limit m n
  unfold distance arm
  omega

theorem same (N : Nat) : distance N m=distance N n ↔ m=n := by
  rw [distance,distance,Duel.separate]
  unfold scale ForwardLoom.History.index
  exact ⟨fun e => Nat.mul_left_cancel (Nat.two_pow_pos _) (Nat.add_left_cancel e),
    fun e => by rw [e]⟩

theorem test (z : Bool) :
    ForwardLoom.Duel.Accept (plan m n).east (plan m n).west (!z) ↔ m≠n ∨ z=sense (Duel.size m n) := by
  change (distance (Duel.size m n) m≠distance (Duel.size m n) n ∨
    ((!z) ^^ ForwardLoom.Toggle.mark (arm (Duel.size m n) (scale (Duel.size m n) m)))=true) ↔ _
  rw [ne_eq,same,Duel.polarity]
  cases z <;> cases sense (Duel.size m n) <;> simp

theorem installed : start m n b=(plan m n).start (shift (Duel.size m n)+launch 0 (raw m n b)) := by
  rw [start,code,Sync.compiled,origin]
  simp only [Duel.length,Duel.leftValue,Duel.rightValue]
  rfl

end Rule30.SparseTag.Tuned
