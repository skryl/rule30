import Rule30.TrackChimeFrostFlightStencilEast

/-! Two adjacent raw sites in one row classify a command.
The first contact precedes the next logical launch. The next
copy has enough slack to link successive stencils at unit speed. -/
namespace Rule30.TrackChime.Frost.Flight.Stencil
open HiddenTile.Ivy.Fifo (Word)
open Online (At)
set_option Elab.async false
set_option maxHeartbeats 500000

def pairAt (x : Row) (i n k : Nat) :=
  let t := instant i n k
  let a := receiver i t
  (run x t a,run x t (a+1))

def readPair (s : Bool × Bool) := if s.2 then none else some (!s.1)

theorem pairLaw {w u : Word} {i n : Nat} (g : Online.At w i u n) (k : Nat) :
    readPair (pairAt (seed w) i n k)=u.head? := by
  have z := singleCell g k
  change (if east (seed w) i (instant i n k) then none
    else some (!run (seed w) (instant i n k) (receiver i (instant i n k))))=_
  cases u with
  | nil => rw [if_pos (z.mpr rfl)];rfl
  | cons b u =>
    rw [if_neg (mt z.mp (by simp)),western g,Bool.not_not,List.head?_cons]

theorem promptRead (P : CTS.Program) (w : Word) (i : Nat)
    (l : HiddenTile.Ivy.Fifo.line P w i≠[]) :
    instant i (Online.start P w i) 0<Online.start P w (i+1) := by
  have a := deadline P w i l
  have e := (range i).2
  rw [instant,Nat.mul_zero,Nat.add_zero];omega

theorem path (i n m : Nat) (l : n≤m) (x y : Nat) (u : x≤1) (v : y≤1) :
    let t := instant i n 1
    let s := instant (i+1) m 1
    cone t (receiver i t+↑x) s (receiver (i+1) s+↑y) := by
  have a := (limits i).2.2
  have b := scale i
  have c := scale (i+1)
  have z := stretched i
  have d := west i
  dsimp only
  unfold cone receiver instant
  omega

theorem retry (i n k : Nat) :
    instant i n (k+1)=instant i n k+4*unitAt i ∧
    receiver i (instant i n (k+1))=receiver i (instant i n k)+4*↑(unitAt i) := by
  unfold instant receiver
  rw [Nat.mul_succ,←Nat.add_assoc];omega

theorem reference {w u : Word} {i n : Nat} (g : Online.At w i u n) (l : w.length≤i) :
    let s := unitAt i-age w
    let r := s+lead i
    east (seed w) i r=true ∧ (∀t,t<lead i → east (seed w) i (s+t)=false) ∧
      r+4*unitAt i≤instant i n 1 := by
  have a := loaded w i l
  have d := firstEast w i a
  have y := Nat.le_mul_of_pos_left (unitAt i) (show 0<1+Snap.pack u by omega)
  rw [←show age w+n=(1+Snap.pack u)*unitAt i from g] at y
  refine ⟨d.1,d.2,?_⟩
  dsimp only
  rw [instant,Nat.mul_one];omega

end Rule30.TrackChime.Frost.Flight.Stencil
