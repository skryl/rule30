import Rule30.BobbinLogicTailPrimeEpochCycleRun

/-!
A gate at the end of a blank gap. The last controller bit crosses two
rays per tick. Two arbitrary operand rays immediately after a gap of
2D low cells interact with it just after a D-tick command. When D is
odd, this implements a controlled flip of the second operand.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochCycle
open RingScan
open Ruler (frame)
open Grid.Revisit.Visit.Three (drift)

set_option Elab.async false
set_option maxHeartbeats 3000000

variable {x : Row} {s : Tape} {r t d k : Nat}

def ray (x : Row) (t i : Nat) := frame x t (-↑i)
def Gap (x : Row) (r d : Nat) := ∀j,r<j → j≤r+2*d → x (-↑j)=false

theorem raw (x : Row) (t i : Nat) :
    ray x t i=Rule30.run x t (↑t-↑i) := by
  rw [ray,Ruler.frame]
  congr 1
  omega

theorem update (x : Row) (t i : Nat) :
    ray x (t+1) (i+2)=(ray x t (i+2) ^^ (ray x t (i+1) || ray x t i)) := by
  simp only [ray,drift]
  rw [show -↑(i+2:Nat)+1= -↑(i+1:Nat) by omega,show -↑(i+2:Nat)+2= -↑i by omega]

theorem Gap.front (h : Gap x r d) (l : t≤d) :
    ray x t (r+2*t)=x (-↑r) ∧
    ∀j, r+2*t<j → j≤r+2*d → ray x t j=false := by
  induction t with
  | zero => simpa only [ray,Ruler.origin,Nat.mul_zero,Nat.add_zero] using
      And.intro (rfl : x (-↑r)=x (-↑r)) h
  | succ t ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    constructor
    · rw [show r+2*(t+1)=r+2*t+2 by omega,update,b _ (by omega) (by omega),
        b _ (by omega) (by omega),a];simp
    intro j hj v
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2≤j)
    rw [Nat.add_comm 2,update,b _ (by omega) (by omega),b _ (by omega) (by omega),
      b _ (by omega) (by omega)];rfl

theorem Gap.wait (h : Gap x r d) (l : t≤d) :
    let a := x (-↑(r+2*d+1:Nat))
    let b := x (-↑(r+2*d+2:Nat))
    ray x t (r+2*d+1)=a ∧ ray x t (r+2*d+2)=(b ^^ (a && decide (t%2=1))) := by
  dsimp only
  induction t with
  | zero => simp [ray,Ruler.origin]
  | succ t ih =>
    obtain ⟨u,v⟩ := ih (by omega)
    have z := (h.front (by omega : t≤d)).2
    have q : ray x (t+1) (r+2*d+1)=x (-↑(r+2*d+1:Nat)) := by
      have e := update x t (r+2*d-1)
      rw [show r+2*d-1+2=r+2*d+1 by omega,show r+2*d-1+1=r+2*d by omega,
        u,z (r+2*d) (by omega) (by omega),z (r+2*d-1) (by omega) (by omega)] at e
      simpa using e
    refine ⟨q,?_⟩
    rw [update,u,v,z _ (by omega) (by omega),Bool.or_false]
    by_cases e : t%2=1
    · simp [e,show ¬(t+1)%2=1 by omega,Bool.xor_assoc]
    simp [e,show (t+1)%2=1 by omega]

theorem Gap.write (h : Gap x r d) (od : d%2=1) :
    let a := x (-↑(r+2*d+1:Nat))
    let b := x (-↑(r+2*d+2:Nat))
    ray x (d+1) (r+2*d+2)=(b ^^ (x (-↑r) && !a)) := by
  obtain ⟨u,v⟩ := h.wait (Nat.le_refl _)
  dsimp only
  rw [update,u,v,(h.front (Nat.le_refl _)).1,decide_eq_true od,Bool.and_true]
  exact (show ∀ a b c : Bool, ((b ^^ a) ^^ (a || c))=(b ^^ (c && !a)) by decide) _ _ _

theorem installedGap (l : ∀j<2*d,s j=false) (x : Row) (r p i : Nat) :
    Gap (install x r p i s) r d := by
  intro j a b
  have e := congrFun (suffix x r p i s) (j-(r+1))
  rwa [tail,Nat.add_sub_of_le (by omega : r+1≤j),l _ (by omega)] at e

/-- The ordinary first tick of the next command uses the incoming
literal selector to compute a controlled write. -/
theorem controlled (x : Row) (r i k : Nat) (s : Tape)
    (l : ∀j<2*duration 1 k,s j=false) :
    let d := duration 1 k
    let c := frame x i (-↑r)
    ray (install x r 1 i s) (d+1) (r+2*d+2)=(s (2*d+1) ^^ (c && !s (2*d))) := by
  let d := duration 1 k
  have od : d%2=1 := by rw [show d=duration 1 k by rfl,duration,Nat.one_mul,Nat.pow_succ];omega
  have a := congrFun (suffix x r 1 i s) (2*d)
  have b := congrFun (suffix x r 1 i s) (2*d+1)
  rw [tail,show r+1+2*d=r+2*d+1 by omega] at a
  rw [tail,show r+1+(2*d+1)=r+2*d+2 by omega] at b
  have g := (installedGap l x r 1 i).write od
  dsimp only at g ⊢
  rw [a,b,header _ _ _ _ _ (-↑r) (by omega),Nat.one_mul] at g
  exact g

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochCycle
