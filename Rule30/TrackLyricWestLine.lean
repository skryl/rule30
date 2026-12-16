import Rule30.TrackLyricWestGap
import Rule30.TrackLyricRays

/-! A predetermined one-cell scan. The only parameters are two constants
of the fixed panel. Every enabled path segment travels east along a
single ray. The physical western edge reaches it at the proposed seed
date. The path never tests the source or an input-dependent schedule. -/
namespace Rule30.TrackLyric.West
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
set_option Elab.async false
set_option maxHeartbeats 950000

def period (p : CTS.Program) := (Queue.panel p).P
def age (p : CTS.Program) (n : Nat) := period p*target n+1
def armed (q : Nat) := 8^(rank q)*9586982≤q ∧ q<target (rank q) ∧ rank q%8=0
instance (q : Nat) : Decidable (armed q) := by unfold armed;infer_instance
def site (p : CTS.Program) (t : Nat) : Int :=
  let q := t/period p
  if armed q then (↑t:Int)-2*↑(age p (rank q)) else t+Queue.stop p+1
def bit (p : CTS.Program) (x : Row) (t : Nat) := run x t (site p t)

variable {p : CTS.Program} {w : Word} {t n k : Nat}

theorem positive (p : CTS.Program) : 0<period p := (Queue.panel p).e.positive _

theorem west (p : CTS.Program) (w : Word) (t : Nat) :
    Center.Edge (run ((Queue.code p).row w) t) (Queue.start p w-t) := by
  have h : Center.Edge ((Queue.code p).row w) (Queue.start p w) := by
    refine ⟨Rays.edge p w,?_⟩
    intro i u
    rw [Queue.encoded,Queue.outside _ _ _ (.inl u)]
  exact h.after t

theorem clear (p : CTS.Program) (w : Word) (t : Nat) :
    run ((Queue.code p).row w) t (t+Queue.stop p+1)=false := by
  have h (j : Int) (l : Queue.stop p<j) : (Queue.code p).row w j=false := by
    rw [Queue.encoded,Queue.outside _ _ _ (.inr l)]
  have a := (Pulse.dark h t).2 (Queue.stop p+1) (by omega)
  rw [Ruler.frame] at a
  rwa [show (↑t:Int)+Queue.stop p+1=Queue.stop p+1+t by omega]

theorem silent (w : Word) (l : ¬armed (t/period p)) :
    bit p ((Queue.code p).row w) t=false := by
  simp only [bit,site,if_neg l,clear]

theorem passed (b : bit p ((Queue.code p).row w) t=true) :
    armed (t/period p) ∧ age p (rank (t/period p))≤Queue.stamp p w+t := by
  have l : armed (t/period p) := by
    apply Classical.byContradiction
    intro h
    rw [silent w h] at b
    contradiction
  refine ⟨l,?_⟩
  simp only [bit,site,if_pos l] at b
  apply Nat.le_of_not_gt
  intro g
  rw [(west p w t).2 _ (by unfold Queue.start;omega)] at b
  contradiction

theorem arrival (l : w.length≤n) (z : n%8=0)
    (e : Queue.stamp p w+t=age p n) :
    rank (t/period p)=n ∧ armed (t/period p) ∧
      bit p ((Queue.code p).row w) t=true := by
  have d : t/period p+(Queue.body w+1)=target n := by
    rw [Queue.stamp,Queue.formula,Nat.pow_zero,Nat.one_mul,age,←period] at e
    rw [←Nat.add_mul_div_left _ _ (positive p),
      show t+period p*(Queue.body w+1)=period p*target n by omega,
      Nat.mul_div_cancel_left _ (positive p)]
  have u := inside d l
  have r := decoded u
  have a : armed (t/period p) := by rw [armed,r];exact ⟨u.1,u.2,z⟩
  refine ⟨r,a,?_⟩
  simp only [bit,site,if_pos a,r]
  rw [show (↑t:Int)-2*↑(age p n)=Queue.start p w-t by unfold Queue.start;omega]
  exact (west p w t).1

def line (p : CTS.Program) (w : Word) (k : Nat) :=
  (iterateSource CTS.next (CTS.initial p w) k).tape

def opening (p : CTS.Program) (w : Word) :=
  DoubleRelay.Bobbin.Track.Contact.Open p.size (Queue.data p).length ((Queue.code p).row w)

theorem measured (o : opening p w k t) :
    Queue.stamp p w+t=period p*scale k (line p w k)+1 ∧
    t/period p+(Queue.body w+1)=scale k (line p w k) := by
  have h := o.full.2.2.2
  rw [launch,Queue.formula,Nat.pow_zero,Nat.one_mul,←period,←line] at h
  constructor
  · rw [Queue.stamp,Queue.formula,Nat.pow_zero,Nat.one_mul,←period];omega
  rw [←Nat.add_mul_div_left _ _ (positive p),h,Nat.mul_div_cancel_left _ (positive p)]

theorem unique (o : opening p w k t) (b : bit p ((Queue.code p).row w) t=true)
    (l : w.length≤rank (t/period p)) :
    k=rank (t/period p) ∧ line p w k=seed := by
  obtain ⟨a,d⟩ := passed b
  obtain ⟨c,h⟩ := measured o
  rw [age,c] at d
  have g := Nat.le_of_mul_le_mul_left (Nat.le_of_succ_le_succ d) (positive p)
  apply identify
  apply Nat.le_antisymm _ g
  apply Nat.le_of_not_gt
  intro r
  have u := gap _ _ _ r
  have y := Nat.le_trans (size w) (Nat.pow_le_pow_right (by decide : 0<8) l)
  unfold armed at a
  omega

end Rule30.TrackLyric.West
