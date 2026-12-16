import Rule30.DoubleRelayBobbinTrackSeven
import Rule30.TrackChimeTrioWatch

/-! Install the same western row for every program, input and source type.
The schedule repeats after 28 physical subslots. -/
namespace Rule30.TrackChime.Seven
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Ready span code place placed repeating limit)
open Routing.Op (LeftEq)
open Beacon.Long (test count)
open Trio (State touch encode slot bit same blank detector)
set_option Elab.async false
set_option maxHeartbeats 1200000

def mode (m : Nat) := driver (active (m/4)) m
def focus (m : Nat) := pin (active (m/4)) m
def tape (m : Nat) := slot (mode m) (focus m) (focus (m+1))

def layers (m : Nat) : Nat → Row
  | 0 => fun _ => false
  | k+1 => tape m (layers (m+1) k)

def control (m : Nat) : Row := fun j =>
  if j<0 then layers m ((-j).toNat/1048576+1) j else false

def initial := encode (focus 0) 0
def install (east : Row) : Row := fun j =>
  if j<0 then control 0 j else if j<↑(span initial)
    then (code initial).testBit j.toNat else east (j-↑(span initial))

def Armed (x : Row) := Ready x (control 0) initial

def reg (x : Row) : Nat → State
  | 0 => 0
  | m+1 => touch (mode m) (focus m) (reg x m) (bit x m)

variable {x : Row} {m n t : Nat}

theorem stable (m i k : Nat) (j : Int) (l : j<0)
    (a : -j≤1048576*↑i) (b : -j≤1048576*↑k) :
    layers m i j=layers m k j := by
  induction i generalizing m k j with
  | zero => omega
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [layers,layers]
      apply same _ _ _ l
      intro u p q
      exact ih _ _ _ q (by omega) (by omega)

theorem released (m : Nat) : LeftEq (control m) (tape m (control (m+1))) := by
  intro j l
  rw [control,if_pos l,layers]
  apply same _ _ _ l
  intro u p q
  rw [control,if_pos q]
  exact stable _ _ _ _ q (by omega) (by omega)

theorem ready (east : Row) : Armed (install east) := by
  constructor
  · intro j l
    rw [install,if_pos l]
  intro k l
  rw [install,if_neg (by omega),if_pos (by omega),Int.zero_add]
  rfl

theorem free (east : Row) (j : Int) (l : 0≤j) :
    install east (↑(span initial)+j)=east j := by
  rw [install,if_neg (by omega),if_neg (by omega),show
    (↑(span initial):Int)+j-↑(span initial)=j by omega]

theorem visit (g : Armed x) (m : Nat) :
    Ready (run x (1048576*m)) (control m) (encode (focus m) (reg x m)) := by
  induction m with
  | zero => exact g
  | succ m ih =>
    rw [Nat.mul_succ,run_add,reg]
    exact Trio.step (h:=mode m) (r:=focus m) (q:=focus (m+1)) (s:=reg x m)
      ⟨ih.base.trans (released m),ih.word⟩

theorem loaded (g : Armed x) (m : Nat) :
    Ready (run x (1048576*m)) (tape m (control (m+1))) (encode (focus m) (reg x m)) :=
  ⟨(visit g m).base.trans (released m),(visit g m).word⟩

theorem watch (g : Armed x) (dense : Bool) (m u : Nat) (l : u<1048576) :
    test count dense x (1048576*m+u) ↔ reg x m=3 ∧ u=15163 := by
  have b := blank (loaded g (m+1))
  rw [Nat.mul_succ,run_add] at b
  rw [Beacon.Long.shift]
  exact detector (loaded g m) b _ l

theorem sensor (g : Armed x) (dense : Bool) (t : Nat) :
    test count dense x t ↔ ∃m,t=1048576*m+15163 ∧ reg x m=3 := by
  constructor
  · intro a
    obtain ⟨p,q⟩ := (watch g dense (t/1048576) (t%1048576) (by omega)).mp
      (by rw [Nat.div_add_mod];exact a)
    exact ⟨_,by omega,p⟩
  rintro ⟨m,rfl,p⟩
  exact (watch g _ _ _ (by decide)).mpr ⟨p,rfl⟩

theorem repeatMode (m : Nat) : mode (m+28)=mode m := by
  unfold mode driver active date
  rw [show (4194304*((m+28)/4))%7=(4194304*(m/4))%7 by omega,
    show (m+28)%4=m%4 by omega]

theorem repeatFocus (m : Nat) : focus (m+28)=focus m := by
  unfold focus pin active date
  rw [show (4194304*((m+28)/4))%7=(4194304*(m/4))%7 by omega,
    show (m+28)%4=m%4 by omega]

theorem periodic (m : Nat) : control (m+28)=control m := by
  have a (n k : Nat) : layers (k+28) n=layers k n := by
    induction n generalizing k with
    | zero => rfl
    | succ n ih =>
      rw [layers,layers,tape,tape,repeatMode,repeatFocus,show k+28+1=k+1+28 by omega,
        repeatFocus,ih]
  funext j
  rw [control,control,a]

def round := 1048576*28

theorem exterior :
    ∃a p,0<p ∧ a+p≤limit round round ∧ Birch.Exterior (control 0) a p := by
  have z : Armed (place (control 0) initial) := placed _ _
  have e := (visit z 28).base
  rw [show control 28=control 0 from periodic 0] at e
  apply repeating (i:=initial) (by decide) (by unfold round;omega)
  intro j l
  rw [Fir.view,Int.sub_self,Int.zero_add]
  exact e _ l

end Rule30.TrackChime.Seven
