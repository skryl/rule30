import Rule30.ForwardEdgeGap

/-!
Each contact establishes a port on the actual pair of adjacent
sites. The side latch selects one of the two sites to follow.
No part of this interface uses the age or rank of a tap.
-/
namespace Rule30.ForwardEdge
open Ruler (frame)
open Rotor.Front.Pair.Compass
open Queue (panel data budget)
open CTS (Program)
open ForwardDelay (view)
open ForwardPulse (rail)
open ForwardTandem (Cursor Aligned Film)
open ForwardBounce (Desk AtLevel)
open ForwardLocal (offset now lag left signal sample Locate)

structure Port where
  pose : Desk
  lower : Bool

def ray (z : Port) := rail (-2) z.pose.lag+offset z.lower

def literal (d : Nat) (z : Port) (t : Nat) :=
  frame z.pose.scene (t-now d z.pose) (offset z.lower)

def mark (d : Nat) (z : Port) (u : Nat) :=
  signal z.pose.lag z.lower (sample z.pose.lag z.lower z.pose.scene (budget d u))

def index (p : Program) (z : Port) (j : Nat) : Cursor :=
  ⟨z.pose.time,(panel p).tap j⟩

def film (p : Program) (O : Nat) : Film := fun t => (panel p).stream (O+t)

structure At (p : Program) (O : Nat) (z : Port) (j T : Nat) : Prop where
  date : O+z.pose.time=T
  level : AtLevel T j
  delay : z.pose.lag=lag (index p z j)
  side : z.lower=left (index p z j)
  scene : z.pose.scene=view ((panel p).stream T) z.pose.lag (rail (-2) z.pose.lag)

variable {p : Program} {z : Port} {O j T : Nat}

theorem At.aligned (f : At p O z j T) :
    Aligned p (film p O) (index p z j) T := by
  obtain ⟨m,u⟩ := f.level
  refine ⟨by rw [u];exact Nat.mul_pos (Nat.two_pow_pos _) (by omega),?_,?_⟩
  · intro k
    rw [film,index,←Nat.add_assoc,f.date]
  simp only [film,index,f.date,u]
  exact ForwardTandem.top ..

theorem At.position (f : At p O z j T) : ray z=(panel p).tap j := by
  rw [ray,f.delay,f.side]
  rw [show ∀ b : Bool, offset b=ForwardPulse.side (.held b) by intro b;cases b <;>rfl]
  exact ForwardDuet.selected f.aligned

theorem At.early (f : At p O z j T) : z.pose.lag<budget (data p).length (2^j) := by
  obtain ⟨m,e⟩ := f.level
  rw [f.delay]
  by_cases u : budget (data p).length (2^j)≤lag (index p z j)
  · have l := ForwardDuet.soon f.aligned u
    rw [f.aligned.new e] at l;contradiction
  omega

theorem At.pulses (f : At p O z j T) (u : Nat) :
    mark (data p).length z u ↔ ∃ n : Nat, u=(2*n+1)*2^j := by
  have y : z.pose.scene=ForwardLocal.contact (film p O) (index p z j) := by
    rw [f.scene,f.delay,ForwardLocal.contact]
    simp only [film,index,f.date]
  rw [mark,y,f.delay,f.side,ForwardLocal.test f.aligned]
  simp only [film,index,←Nat.add_assoc,f.date]
  exact (blank_iff p _ _).trans (intervals f.level _)

theorem At.value (f : At p O z j T) {t m : Nat} (u : z.pose.time≤t)
    (e : now (data p).length z.pose≤budget (data p).length t+m) :
    literal (data p).length z (budget (data p).length t+m)=
      frame ((panel p).stream (O+t)) m ((panel p).tap j) := by
  let d := (data p).length
  have l : z.pose.lag+(budget d t+m-now d z.pose)=budget d (t-z.pose.time)+m := by
    have h := ForwardDuet.times d z.pose.time (t-z.pose.time)
    rw [Nat.add_sub_of_le u] at h
    change now d z.pose≤budget d t+m at e
    unfold now at *
    omega
  rw [literal,f.scene,ForwardDelay.along,view,l,←ray,f.position,Ruler.add]
  have q : frame ((panel p).stream T) (budget d (t-z.pose.time))=
      (panel p).stream (O+t) := by
    have k := (panel p).clock T (t-z.pose.time)
    rw [show T+(t-z.pose.time)=O+t by have := f.date;omega] at k
    exact k
  rw [q]

end Rule30.ForwardEdge
