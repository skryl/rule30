import Rule30.TrackChimeShortRescue
import Rule30.PentaVisits

/-! A protected eleven-tick oscillator beside the literal input
and genuine cyclic table, for any finite binary tag program. -/
namespace Rule30.TrackChime.Cone
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Queue
open Fast (Clock)

set_option Elab.async false
set_option maxHeartbeats 2000000

def row (p : CTS.Program) (w : Word) := Short.install (Penta.Observer.row p w)
def period (p : CTS.Program) (w : Word) := (TrackOrigin.board p w).P

theorem dyadic (p : CTS.Program) (w : Word) : ∃n,period p w=2^n := by
  rw [period,TrackOrigin.scale]
  change ∃n,2^(w.length+1)*(2*2^((Rotor.Front.Pair.Compass.Queue.data p).length+2-3)*2^4)=2^n
  rw [←Nat.pow_succ',←Nat.pow_add,←Nat.pow_add]
  exact ⟨_,rfl⟩

theorem phase (p : CTS.Program) (w : Word) (j : Nat) :
    period p w*2^j%143≠0 := by
  have f (n : Nat) : 2^n%143≠0 := by
    induction n with
    | zero => decide
    | succ n ih => rw [Nat.pow_succ];omega
  obtain ⟨a,g⟩ := dyadic p w
  rw [g,←Nat.pow_add]
  exact f _

theorem source (p : CTS.Program) (w : Word) :
    ∀i≥(0:Int),Ruler.frame (Penta.Observer.row p w) (period p w) i=Penta.Observer.row p w i := by
  have e : Penta.Observer.row p w=(TrackOrigin.board p w).e.seed := TrackOrigin.literalRow _ _
  rw [e]
  exact Cycle.returns _ (TrackOrigin.board p w).e.ready _

theorem returns (p : CTS.Program) (w : Word) :
    ∀i≥(8:Int),Ruler.frame (row p w) (period p w) i=row p w i := by
  intro i l
  have h : ∀j≥(8:Int),row p w j=HiddenTile.Fir.view (Penta.Observer.row p w) (-8) j := by
    intro j b
    rw [row,Short.data _ _ b,HiddenTile.Fir.view]
    congr 1;omega
  rw [Ruler.same h _ _ l,Ruler.frame,HiddenTile.Fir.view_run,HiddenTile.Fir.view,
    row,Short.data _ _ l,←source p w (i-8) (by omega),Ruler.frame]
  congr 1;omega

def distance (p : CTS.Program) (w : Word) (j : Nat) :=
  8+period p w*2^j+Short.reach (period p w*2^j%143)

def clock (p : CTS.Program) (w : Word) : Clock where
  x := row p w
  d := 8
  P := period p w
  E := 0
  H := returns p w
  B := distance p w
  L j := by
    have h := Short.bounds _ (phase p w j)
    exact Short.shifted _ _ _ h.1 h.2.2

theorem depth (p : CTS.Program) (w : Word) (j : Nat) :
    (clock p w).tap j+↑j<8 := by
  induction j with
  | zero =>
    have h := ((clock p w).change 0).1
    rw [Clock.row,Nat.pow_zero,Nat.mul_one] at h
    by_cases b : 8≤(clock p w).tap 0
    · exact False.elim (h (returns p w _ b))
    omega
  | succ j ih =>
    have := (clock p w).decrease j
    omega

theorem floor (p : CTS.Program) (w : Word) (j : Nat) :
    -↑(period p w*2^j:Nat)-7≤(clock p w).tap j := by
  let c := clock p w
  have d : c.distance j≤distance p w j := (Odometer.first_spec (c.delta j) (c.B j)).1
  have e := (Short.bounds _ (phase p w j)).2.1
  unfold distance at d
  change _≤(8:Int)-↑(c.distance j)
  omega

end Rule30.TrackChime.Cone
