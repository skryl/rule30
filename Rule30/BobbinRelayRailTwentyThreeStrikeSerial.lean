import Rule30.BobbinRelayRailTwentyThreeStrikeMargin

/-! Read selected operands on a westbound scan. A periodic head need only advance 142 sites west every 230 ticks. At the constructed dates each selected three-tick record agrees with its parallel version. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {i j t n : Nat} {a x y z : Data} {p : Bool} {q : Bool → Bool} {r : Bool → Bool → Bool}

def seeing (a : Data) (t i : Nat) := run (active 0 a) (t+230*i) (↑t-5-142*↑i)

theorem sampleAt (a : Data) (t i : Nat) : seeing a t i=pins 0 (t+230*i) a i := by
  rw [seeing,pins,sample,frame,show pin i+0+↑(t+230*i:Nat)=↑t-5-142*↑i by unfold pin;omega]

theorem eventuallyFresh (a : Data) (h : t≤19*i) :
    seeing a t i=(a i ^^ pattern t) := by
  rw [sampleAt,ready _ (by omega),pattern,pattern,show (t+230*i)%46=t%46 by omega]

def matchAt (a : Data) (t i : Nat) := ∀v≤2,seeing a (t+v) i=pins 0 (t+v) a i

theorem still (a : Data) (h : t+2≤19*i) : matchAt a t i := by
  intro v l
  rw [eventuallyFresh _ (by omega),ready _ (by omega)]

theorem matchAt.later (h : matchAt a t i) (l : i≤j) (m : Nat) :
    matchAt a (t+clockSize j*m) i := by
  intro v w
  have p := h v w
  unfold clockSize
  rw [sampleAt,show t+Reset.duration 0 j*m+v+230*i=(t+v+230*i)+Reset.duration 0 j*m by omega,
    show t+Reset.duration 0 j*m+v=(t+v)+Reset.duration 0 j*m by omega,
    Three.rotate _ _ _ l,Three.rotate _ _ _ l,←sampleAt]
  exact p

theorem sameScan (w : t<7993) (x y z : Data) (n : Nat) (a : Data) :
    ∀i<n,matchAt a (schedule t x y z n) (depth (i+1)) := by
  induction n with
  | zero => intro i l;omega
  | succ n ih =>
    intro i l
    rw [schedule]
    by_cases b : i=n
    · subst i
      apply still
      have v := short (duration w x y z n) (x n) (y n) (z n)
      rw [depth]
      omega
    exact (ih i (by omega)).later (depthBound (by omega : i+1≤n)) _

theorem twoViews (p : Bool) (q : Bool → Bool) (r : Bool → Bool → Bool) (x y z : Data) (n : Nat) :
    ∃s,∀m,let t := s+clockSize (depth n)*m
      Three.applies t p q r ∧ ∀a : Data,∀i<n,
        triple a (depth (i+1)) t (x i) (y i) (z i) ∧ matchAt a t (depth (i+1)) := by
  obtain ⟨t,w,h⟩ := Three.complete p q r
  obtain ⟨g,u⟩ := scheduled w h x y z n
  refine ⟨schedule t x y z n,fun m => ?_⟩
  have e : 2≤depth n := depthBound (Nat.zero_le n)
  exact ⟨g.later e m,fun a i l =>
    ⟨(u a i l).again (depthBound l) m,(sameScan w x y z n a i l).later (depthBound l) m⟩⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
