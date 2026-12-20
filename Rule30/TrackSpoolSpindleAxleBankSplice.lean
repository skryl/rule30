import Rule30.TrackSpoolSpindleAxleBankProbe

/-!
Install the independent bank literally on the initial row. The
former western periodic field between launch and the new bank is
the guard. No part of the bank is obtained by evaluating a control
transition or by pulling a bank input through the earlier serializer.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Bank
open Weighted (Op Q cells)
open Watch.Four.Rail (Same)
open Ruler (frame background)
open Station (Beats)
set_option maxHeartbeats 1150000
set_option maxRecDepth 6100

def guard (T : Nat) := T/10+3
def gap (T n : Nat) := 2*(3*T/5+3)+1+n%2
def port (T n : Nat) : Int := -20*↑(gap T n)
def pads (g : Nat) := List.replicate g Weighted.pad
def fence (T n : Nat) := port T n+20*↑(guard T)
def plant (x : Row) (T : Nat) (w : List Entry) : Row := fun i =>
  let j := port T w.length
  if i<j then Weighted.initial j 0 (script w) i else x i

theorem distances (T n : Nat) :
    port T n+2*↑T<fence T n ∧ fence T n≤ -↑(22*T:Nat) ∧ port T n<0 := by
  unfold fence port guard gap
  omega

variable {x : Row} {j : Int} {T n L : Nat} {w : List Entry} {b : Bool} {v : List Op}

theorem addPads (h : Weighted.Tape x j v) (a : j%20=0) (n : Nat)
    (p : ∀i,j≤i → i<j+20*↑n → x i=background i) :
    Weighted.Tape x (j+20*↑n) (pads n++v) := by
  induction n with
  | zero => simpa [pads] using h
  | succ n ih =>
    rw [pads,List.replicate_succ,List.cons_append,Weighted.Tape,
      show Weighted.width Weighted.pad=20 by rfl,
      show j+20*↑(n+1)-↑(20:Nat)=j+20*↑n by omega]
    refine ⟨?_,ih (fun i l e => p _ l (by omega))⟩
    intro i l
    rw [p _ (by omega) (by omega),Ruler.background,
      show ((j+20*↑n+↑i)%20).toNat=i by omega]

theorem literal (x : Row) (T : Nat) (w : List Entry) :
    Weighted.Tape (plant x T w) (port T w.length) (script w) := by
  have s := (Weighted.initialized (port T w.length) 0 (script w)).tape
  simpa using s.shift (y:=plant x T w) 0 (by
    intro i l
    rw [Int.add_zero,plant,if_pos l])

theorem steady (h : Weighted.Steady x j) (k : Nat) (i : Int) (l : i<j-↑(24*k:Nat)) :
    frame x (12*k) i=x i := by
  induction k with
  | zero => rw [Ruler.origin]
  | succ k ih =>
    rw [show 12*(k+1)=12+12*k by omega,Ruler.add]
    refine Eq.trans ?_ (ih (by omega))
    apply light_cone
    intro r _ e
    exact h r (by omega)

theorem safe (a : Same x background (-↑(22*T:Nat))) (g : Beats T) (w : List Entry) :
    Weighted.Tape (frame (plant x T w) T) (port T w.length) (script w) := by
  have d := distances T w.length
  have f := addPads (literal x T w) (by unfold port;omega) (guard T) (by
    intro i l h
    rw [plant,if_neg (by omega)]
    exact a i (by change i<fence T w.length at h;omega))
  have e := (literal x T w).shift (y:=frame (plant x T w) T) 0 (by
    intro i l
    rw [Int.add_zero]
    have z : 12*(T/12)=T := by unfold Beats at g;omega
    have t := steady f.safe.1 (T/12) i (by unfold fence at d;omega)
    rwa [z] at t)
  rwa [Int.add_zero] at e

theorem clean (x : Row) (T : Nat) (w : List Entry) (t : Nat) :
    ∀i,port T w.length≤i → frame (plant x T w) t i=frame x t i :=
  Ruler.same (fun _ l => if_neg (by omega)) t

theorem launch (a : Same x background (-↑(22*T:Nat))) (g : Beats T)
    (h : Launch (frame x T) 0 L (!b)) (w : List Entry) :
    Weighted.Ready (frame (plant x T w) T) 0 (Ruler.pulse (!b))
      (pads (gap T w.length)++script w) := by
  have d := distances T w.length
  have r : port T w.length+20*↑(gap T w.length)=0 := by unfold port;omega
  have p := addPads (safe a g w) (by unfold port;omega) (gap T w.length) (by
    intro i l z
    rw [clean _ _ _ _ _ l]
    have v := left h i (by omega)
    rwa [view,Int.zero_add] at v)
  rw [r] at p
  refine ⟨p,?_⟩
  intro i l
  rw [clean _ _ _ _ _ (by omega)]
  exact h.1.reg i l

end Rule30.TrackSpool.Spindle.Axle.Bank
