import Rule30.TrackRideLayout

/-! A single fixed 101-cell exterior and a blank right tail.
Layout size and the western transition depend only on length. -/
namespace Rule30.TrackRide
open HiddenTile.Ivy.Fifo (Word)
open TrackGraft (cycle fixed wraps)
open TrackBrake (pitch)
set_option Elab.async false
set_option maxRecDepth 4000

def seam (t : Nat) := 55+118*t
def extent (t : Nat) := seam t+(101-(seam t+198+9*t)%101)
def left (d : Nat) : Int := ↑(pivot d)-↑(extent (prepare d))
def right (d n : Nat) : Int := east d+↑(pitch (d+1)*(12*n))
def height (w : Word) := (w.length/3).log2
def block (d : Nat) (w : Word) :=
  List.ofFn (fun i : Fin (right d w.length-left d).toNat => row d w (left d+i.val))

def install : Encoding where
  left := fixed
  right := ⟨[false],by decide⟩
  start u := left (height u)
  data u := block (height u) u

theorem tail (t n : Nat) (h : seam t≤n) :
    TrackBrake.prior stock t n=cycle (n+198+9*t) := by
  induction t generalizing n with
  | zero =>
    rw [TrackBrake.prior,stock,if_neg (by unfold seam at h;omega)]
  | succ t ih =>
    rw [TrackBrake.prior,show n+198+9*(t+1)=n+(198+9*t)+9 by omega]
    apply TrackGraft.sync_tail _ (seam t) _ _ n (by unfold seam at *;omega)
    intro i l
    rw [ih _ l,Nat.add_assoc]

theorem western_tail (d : Nat) (w : Word) (j : Int) (l : j<left d) :
    row d w j=fixed.read (left d-j-1).toNat := by
  have a : seam (prepare d)≤(-1-(j-↑(pivot d))).toNat := by
    unfold left extent at l;omega
  rw [row,if_pos (by unfold left at l;unfold east;omega),lane,
    if_pos (by unfold left at l;omega),tail _ _ a,wraps]
  have m : (extent (prepare d)+198+9*prepare d)%101=0 := by unfold extent;omega
  have r (n : Nat) : fixed.read n=cycle (n%101) := by
    simp only [fixed,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
  rw [r]
  apply congrArg cycle
  unfold left at l ⊢
  omega

theorem eastern_tail (d : Nat) (w : Word) (j : Int) (r : right d w.length≤j) :
    row d w j=false := by
  unfold right at r
  rw [row,if_neg (by omega),TrackBrake.finite _ _ _ (by simp only [mask,List.length_set];omega)]

theorem installed (u : Word) : install.row u=row (height u) u := by
  funext j
  simp only [Encoding.row,install,block,List.length_ofFn]
  split
  · rename_i a;exact (western_tail _ _ _ a).symm
  split
  · rename_i a
    simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show left (height u)+↑(j-left (height u)).toNat=j by omega]
  rw [eastern_tail _ _ _ (by omega)]
  simp [Period.read]

theorem material {d : Nat} {w : Word} (e : w.length=2^d*3) :
    install.row w=row d w := by
  rw [installed,height,e,show 2^d*3/3=2^d by omega,Nat.log2_two_pow]

theorem times (u : Word) (t : Nat) :
    alarm.fires (run (install.row u) t) ↔
      t=pivot (height u)+5 ∧ letter u (index (height u))=false := by
  rw [installed];exact (line _ _).times t

end Rule30.TrackRide
