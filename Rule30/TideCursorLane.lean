import Rule30.TideKernelLane
import Rule30.TideCursor
import Rule30.FlareTidepoolEdited

/-! Relate a packed run with an optionally edited moving bit at an
arbitrary date to the physical Tidepool source. -/
namespace Rule30.Penta.Match.Tide
open Rotor.Front.Pair.Compass
open Queue.Fast (Top)
open Queue.Flare
open Rule30.TideKernel
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 800000
variable {x : Row} {t u n v d : Nat}
variable {a : Nat}

private theorem known (n : Nat) :
    ((Tidepool.low (n%11)).testBit 5).toNat=Cursor.drive n := by
  have r : ∀j : Fin 11,((Tidepool.low j.val).testBit 5).toNat=
      (if j.val=0 ∨ j.val=9 then 0 else 1) := by decide
  exact r ⟨n%11,by omega⟩

theorem Lane.ticks (h : Lane (run x t) v) (g : Drives x d) (e : Nat) (l : (d+t)%11=e)
    (n : Nat) : Lane (run x (t+n)) (Cursor.ticks v e n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have a := ih.next g ((e+n)%11) (by omega)
    rw [known] at a
    exact a

def modified (x : Row) (u a : Nat) (f : Bool) : Row :=
  if f then Quiet.Beam.veto x u a else run x u

theorem maintains (h : Tidepool.Pool x) (g : Tidepool.Recovery t u (Cursor.skip u) a)
    (f : Bool) : Drives (modified x u a f) (u%11) := by
  intro j
  cases f
  · rw [modified,if_neg (by decide),←run_add,Tidepool.neighborhood h,
        Tidepool.drive,Tidepool.drive,show (u+j)%11=(u%11+j)%11 by omega]
  rw [modified,if_pos rfl]
  have r := g.remote
  by_cases z : j≤Cursor.skip u
  · rw [Tidepool.clear _ _ _ (by omega),Tidepool.neighborhood h,
        Tidepool.drive,Tidepool.drive,show (u+j)%11=(u%11+j)%11 by omega]
  have q := Tidepool.resetAfter h g.aligned g.remote
  have d := Tidepool.neighborhood q (j-Cursor.skip u)
  rw [←run_add,Nat.add_sub_of_le (by omega)] at d
  rw [d,Tidepool.drive,Tidepool.drive,
    show (j-Cursor.skip u)%11=(u%11+j)%11 by unfold Cursor.skip at *;omega]

theorem Lane.modifiedAt (h : Lane (run x u) v) (f : Bool) (l : 6≤a) :
    Lane (modified x u a f) (Cursor.change v a f) := by
  intro j
  cases f
  · exact h j
  rw [modified,if_pos rfl,Quiet.Beam.veto,h j,Cursor.change,if_pos rfl,
    Nat.testBit_xor,Nat.one_shiftLeft,Nat.testBit_two_pow]
  by_cases z : j=a-6
  · rw [if_pos (by omega),decide_eq_true (by omega)]
    simp
  rw [if_neg (by omega),decide_eq_false (by omega)]
  simp

theorem cursorResult (h : Tidepool.Pool x) (l : Lane x v) (f : Bool)
    (g : Tidepool.Recovery t u (Cursor.skip u) a) (p : t%11=2) :
    run (modified x u a f) (t-u) 6=Cursor.result v u a t f := by
  have w : Drives x 0 := by
    intro j
    rw [Nat.zero_add,Tidepool.neighborhood h]
  have src : Lane (run x 0) v := l
  have early := g.early
  have remote := g.remote
  have z := (src.blocksAt w (by decide) (u/11)).ticks w 0 (by omega) (u%11)
  rw [show 0+11*(u/11)+u%11=u by omega] at z
  have b : Lane (run (modified x u a f) 0)
      (Cursor.change (Cursor.ticks (blocks v (u/11)) 0 (u%11)) a f) :=
    z.modifiedAt f (by omega)
  have c := maintains h g f
  have d := b.ticks c (u%11) (by omega) (Cursor.skip u)
  have j := d.blocksAt c (by unfold Cursor.skip;omega) (Cursor.rounds t u)
  have r := j.endBit c (by unfold Cursor.skip;omega)
  rwa [show 0+Cursor.skip u+11*Cursor.rounds t u+2=t-u by
    unfold Cursor.skip Cursor.rounds at *;omega] at r

end Rule30.Penta.Match.Tide
