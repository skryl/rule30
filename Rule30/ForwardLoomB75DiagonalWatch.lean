import Rule30.ForwardLoomB75DiagonalSlot

namespace Rule30.ForwardLoom.B75.Diagonal
open Rule30.TagRelay Rule30.TagRelay.Apex
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home.Sixteen (Nibble Ready span code)
open Rule30.Ruler (frame)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
open Rule30.Packet (Has agree evolve)
open Rule30.Plan.Packed (join)
set_option Elab.async false
set_option maxHeartbeats 2000000

/-! Arbitrary time and arbitrary eastern continuation. The sequence of
sampled values is always the raw column x=17 on the orbit itself. -/

open Rule30.HiddenTile.Holly.Home.Sixteen (place placed repeating limit)
open Rule30.TrackChime.Beat (kind)
open Rule30.TrackChime.Trio (State latch)
open Beacon.Long (test count)

def date (d n : Nat) := d+1048576*n
def mode (d m : Nat) := kind (date d m)
def tape (p : Policy) (d m : Nat) := slot p (mode d m)
def layers (p : Policy) (d m : Nat) : Nat → Row
  | 0 => fun _ => false
  | k+1 => tape p d m (layers p d (m+1) k)

def control (p : Policy) (d m : Nat) : Row := fun j =>
  if j<0 then layers p d m ((-j).toNat/1048576+1) j else false

def install (p : Policy) (d : Nat) (east : Row) : Row := fun j =>
  if j<0 then control p d 0 j else if j<↑(span (encode 0))
    then (code (encode 0)).testBit j.toNat else east (j-↑(span (encode 0)))

def Armed (p : Policy) (x : Row) (d : Nat) := Ready x (control p d 0) (encode 0)
def data (x : Row) (n : Nat) := run x (1048576*n+13577) 17
def enable (x : Row) (n : Nat) := run x (1048576*n+13578) 17

def scan (p : Policy) (u : Nat → Bool) (d : Nat) : Nat → State
  | 0 => 0
  | n+1 => p.next (mode d n) (scan p u d n) (u n)

abbrev reg (p : Policy) (x : Row) (d : Nat) := scan p (data x) d
variable {p : Policy} {x : Row} {d m n t : Nat}

theorem stable (d m i k : Nat) (j : Int) (l : j<0)
    (a : -j≤1048576*↑i) (b : -j≤1048576*↑k) :
    layers p d m i j=layers p d m k j := by
  induction i generalizing m k j with
  | zero => omega
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [layers,layers]
      apply slotSame p _ l
      intro u hj q
      exact ih _ _ _ q (by omega) (by omega)

theorem released (d m : Nat) : LeftEq (control p d m) (tape p d m (control p d (m+1))) := by
  intro j l
  rw [control,if_pos l,layers]
  apply slotSame p _ l
  intro u hj q
  rw [control,if_pos q]
  exact stable (p:=p) _ _ _ _ _ q (by omega) (by omega)

theorem ready (p : Policy) (d : Nat) (east : Row) : Armed p (install p d east) d := by
  constructor
  · intro j l
    rw [install,if_pos l]
  intro k l
  rw [install,if_neg (by omega),if_pos (by omega),Int.zero_add]
  rfl

theorem free (p : Policy) (d : Nat) (east : Row) (j : Int) (l : 0≤j) :
    install p d east (↑(span (encode 0))+j)=east j := by
  rw [install,if_neg (by omega),if_neg (by omega),show
    (↑(span (encode 0)):Int)+j-↑(span (encode 0))=j by omega]

theorem visit (g : Armed p x d) (m : Nat) :
    Ready (run x (1048576*m)) (control p d m) (encode (reg p x d m)) := by
  induction m with
  | zero => exact g
  | succ m ih =>
    rw [Nat.mul_succ,run_add,reg,scan,data,run_add]
    exact step (p:=p) (h:=mode d m) (s:=reg p x d m) ⟨ih.base.trans (released (p:=p) d m),ih.word⟩

theorem loaded (g : Armed p x d) (m : Nat) :
    Ready (run x (1048576*m)) (tape p d m (control p d (m+1))) (encode (reg p x d m)) :=
  ⟨(visit g m).base.trans (released (p:=p) d m),(visit g m).word⟩

theorem line (g : Armed p x d) (m : Nat) :
    data x m=activeBit (reg p x d m) (cue (run x (1048576*m)) (reg p x d m)) ∧
    enable x m=decide (reg p x d m≠3) := by
  rw [data,enable,run_add,run_add]
  exact report (loaded g m)

theorem watch (g : Armed p x d) (dense : Bool) (m u : Nat) (l : u<1048576) :
    test count dense x (1048576*m+u) ↔ reg p x d m=3 ∧ u=15679 := by
  have b := blank (loaded g (m+1))
  rw [Nat.mul_succ,run_add] at b
  rw [Beacon.Long.shift]
  exact detector (loaded g m) b _ l

theorem sensor (g : Armed p x d) (dense : Bool) (t : Nat) :
    test count dense x t ↔ ∃m,t=1048576*m+15679 ∧ reg p x d m=3 := by
  constructor
  · intro a
    obtain ⟨p,q⟩ := (watch g dense (t/1048576) (t%1048576) (by omega)).mp
      (by rw [Nat.div_add_mod];exact a)
    exact ⟨_,by omega,p⟩
  rintro ⟨m,rfl,p⟩
  exact (watch g _ _ _ (by decide)).mpr ⟨p,rfl⟩

theorem repeatMode (d m : Nat) : mode d (m+35)=mode d m := by
  unfold mode kind date
  rw [show (d+1048576*(m+35))%35=(d+1048576*m)%35 by omega]

theorem periodic (d m : Nat) : control p d (m+35)=control p d m := by
  have a (n k : Nat) : layers p d (k+35) n=layers p d k n := by
    induction n generalizing k with
    | zero => rfl
    | succ n ih =>
      rw [layers,layers,tape,tape,repeatMode,show k+35+1=k+1+35 by omega,ih]
  funext j
  rw [control,control,a]

def round := 1048576*35

theorem exterior (p : Policy) (d : Nat) :
    ∃a z,0<z ∧ a+z≤limit round round ∧ Birch.Exterior (control p d 0) a z := by
  have z : Armed p (place (control p d 0) (encode 0)) d := placed _ _
  have e := (visit z 35).base
  rw [show control p d 35=control p d 0 from periodic (p:=p) d 0] at e
  apply repeating (i:=encode 0) (by decide) (by unfold round;omega)
  intro j l
  rw [Fir.view,Int.sub_self,Int.zero_add]
  exact e _ l

end Rule30.ForwardLoom.B75.Diagonal
