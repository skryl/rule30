import Rule30.DoubleRelayBobbinTrackPostFast
import Rule30.TrackChimeCycleRead

/-! A stationary register can start at a later date and still
supply all moving-clock witnesses on the initial row. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Resume
open TrackChime.Cycle (Active)
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open TrackUniform (gate)
set_option Elab.async false

variable {x : Row} {R p E : Nat}

theorem skew (x : Row) (p E : Nat) : Ruler.frame (run x E) p=run (Ruler.frame x p) E := by
  funext i
  rw [show Ruler.frame x p=HiddenTile.Fir.view (run x p) p by funext j;rw [Ruler.frame,HiddenTile.Fir.view,Int.add_comm]]
  change run (run x E) p (i+↑p)=run (HiddenTile.Fir.view (run x p) p) E i
  rw [HiddenTile.Fir.view_run,HiddenTile.Fir.view,←run_add,←run_add,Nat.add_comm E,Int.add_comm]

theorem noReturn (g : Active (run x E) R) (l : 2*R≤p) :
    ¬∀i : Int,-↑p-2*↑R-↑E≤i → Ruler.frame x p i=x i := by
  intro h
  apply TrackChime.Cycle.cannotReturn g l
  intro i low
  rw [skew]
  exact light_cone (fun _ a _ => h _ (by omega))

def distance (x : Row) (p E R : Nat) :=
  Odometer.first (TrackChime.Cycle.delta x 38 p) (38+p+2*R+E)

theorem witness (g : Active (run x E) R) (l : 2*R≤p) (h : ∀i≥(38:Int),Ruler.frame x p i=x i) :
    Ruler.frame x p (38-↑(distance x p E R))≠x (38-↑(distance x p E R)) := by
  intro a
  have b : TrackChime.Cycle.delta x 38 p (distance x p E R)=false := by
    rw [TrackChime.Cycle.delta,a,Bool.xor_self]
  obtain ⟨_,early,last⟩ := Odometer.first_spec (TrackChime.Cycle.delta x 38 p) (38+p+2*R+E)
  have endAt : distance x p E R=38+p+2*R+E := last b
  apply noReturn g l
  intro i d
  by_cases u : 38≤i
  · exact h i u
  have eq : TrackChime.Cycle.delta x 38 p (38-i).toNat=false := by
    by_cases f : (38-i).toNat<distance x p E R
    · exact early _ f
    rw [show (38-i).toNat=distance x p E R by omega]
    exact b
  rw [TrackChime.Cycle.delta,show (38:Int)-↑(38-i).toNat=i by omega] at eq
  exact (show ∀a b : Bool,(a ^^ b)=false → a=b by decide) _ _ eq

def Header (P w : Word) (x : Row) :=
  ∀j : Int,38≤j → x j=TrackUniform.row P w (j-38)

structure Board (P w : Word) where
  x : Row
  E : Nat
  R : Nat
  pulse : Active (run x E) R
  short : 2*R≤(gate P w).P
  data : Header P w x

variable {P w : Word}

def initial (P w : Word) : Board P w where
  x := TrackChime.Cycle.install false (TrackUniform.row P w)
  E := 0
  R := 17036
  pulse := TrackChime.Cycle.active (TrackChime.Cycle.ready _ _)
  short := Nat.le_trans (by decide) (TrackChime.Cycle.large ..)
  data := TrackChime.Cycle.east _ _

theorem header (g : Header P w x) : ∀i≥(38:Int),Ruler.frame x (gate P w).P i=x i := by
  have a : ∀j≥(38:Int),x j=HiddenTile.Fir.view (TrackUniform.row P w) (-38) j := by
    intro j b
    rw [g _ b,HiddenTile.Fir.view]
    congr 1;omega
  intro i h
  rw [Ruler.same a _ _ h,Ruler.frame,HiddenTile.Fir.view_run,HiddenTile.Fir.view,
    show (-38:Int)+(i+↑(gate P w).P)=i-38+↑(gate P w).P by omega,g _ h]
  exact TrackChime.Cycle.source P w _ (by omega)

def Board.clock (a : Board P w) : Clock where
  x := a.x
  P := (gate P w).P
  d := 38
  E := 0
  H := header a.data
  B j := distance a.x ((gate P w).P*2^j) a.E a.R
  L j := witness (p:=(gate P w).P*2^j) a.pulse (Nat.le_trans a.short (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)))
    (TrackChime.Cycle.returns _ (header a.data) _)

end Rule30.DoubleRelay.Bobbin.Track.Post.Resume
