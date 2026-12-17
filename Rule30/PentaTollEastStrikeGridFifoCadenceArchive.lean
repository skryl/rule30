import Rule30.PentaTollEastStrikeGridFifoCadenceFlags

/-! Every finite observation has arbitrarily late copies. The moving
clock gives agreement on a whole east ray, so this includes positions
and times that are not clock taps or command boundaries. A width bound
obtained inside the late recording suffices for the lookup. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open TrackChime.Cycle (Board)
open Rotor.Front.Pair.Compass
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 1200

theorem repeats {P w : Word} (a : Board P w) (j : Int) (e s v : Nat)
    (l : (settings a).power+(settings a).d+(-j).toNat+1≤e) :
    run a.x (s+2^e*v) (j+↑(s+2^e*v:Nat))=run a.x s (j+↑s) := by
  let r := a.d+(-j).toNat+1
  have b : (settings a).power+r≤e := by
    change (settings a).power+a.d+(-j).toNat+1≤e at l
    unfold r;omega
  obtain ⟨m,h⟩ := Nat.pow_dvd_pow 2 b
  rw [Nat.pow_add,show 2^(settings a).power=a.device.P from rate a] at h
  have q : a.device.tap r<j := by
    have := a.depth r
    unfold r at *
    omega
  have eq (i : Int) (b : j≤i) : Ruler.frame a.x (2^e*v) i=a.x i := by
    have y := a.device.periodic 0 r (m*v) i (Int.lt_of_lt_of_le q b)
    rw [Nat.zero_add,a.device.zero] at y
    rw [h,Nat.mul_assoc,Nat.mul_assoc]
    exact y
  change Ruler.frame a.x (s+2^e*v) j=Ruler.frame a.x s j
  rw [Nat.add_comm,Ruler.add]
  exact Ruler.same eq s j (Int.le_refl _)

/-- Finite input-independent bound. None of the candidate settings are
used to decide the answer, only to overestimate the replay period. -/
def cover : Nat → Nat
  | 0 => 0
  | z+1 => max (cover z) ((fromNumber z).power+(fromNumber z).d)

theorem covers (z m : Nat) (l : z<m) :
    (fromNumber z).power+(fromNumber z).d≤cover m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [cover]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|b
    · exact Nat.le_max_right _ _
    exact Nat.le_trans (ih b) (Nat.le_max_left _ _)

def budget (i : Nat) (j : Int) := cover (2^i)+(-j).toNat+1

variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem sufficient {i : Nat} (l : recording p s (6*i)=false) (j : Int) :
    (settings (machine p s)).power+(settings (machine p s)).d+(-j).toNat+1≤budget i j := by
  rw [←installed,budget]
  have := covers _ _ (upper p s i l)
  omega

theorem replay {i t T : Nat} (l : recording p s (6*i)=false)
    {j : Int} (o : site t=j+↑t) (h : ∃v,T=t+2^budget i j*v) :
    run (machine p s).x T (j+↑T)=recording p s t := by
  obtain ⟨v,rfl⟩ := h
  rw [recording,trace,o]
  exact repeats _ _ _ _ _ (sufficient p s l j)

def fetch (cut i t : Nat) :=
  let j := site t-t
  scheduled j (budget i j) t cut

theorem fetchedLate (cut i t : Nat) (l : recording p s (6*i)=false) :
    cut<fetch cut i t ∧ recording p s (fetch cut i t)=recording p s t := by
  let j := site t-t
  obtain ⟨b,o,h⟩ := planning j (budget i j) t cut
  refine ⟨b,?_⟩
  dsimp only [fetch,recording,trace]
  rw [show site t-↑t=j from rfl,o]
  exact replay p s l (by unfold j;omega) h

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader
