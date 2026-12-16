import Rule30.TrackChimeTrioSlot
import Rule30.HiddenTileHollySixteenPeriod

/-! A fixed western control. For every unknown eastern continuation the same
physical alarm scans all dates, including the gaps between the subslots. -/
namespace Rule30.TrackChime.Trio
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready span code place placed repeating limit)
open Routing.Op (LeftEq)
open Beat (kind)
open Beacon.Long (test count)
set_option Elab.async false
set_option maxHeartbeats 1200000

def date (d n : Nat) := d+2097152*n
def mode (d m : Nat) := kind (date d (m/2))
def focus (d m : Nat) := pin (mode d m) m
def tape (d m : Nat) := slot (mode d m) (focus d m) (focus d (m+1))

def layers (d : Nat) (m : Nat) : Nat → Row
  | 0 => fun _ => false
  | k+1 => tape d m (layers d (m+1) k)

def control (d m : Nat) : Row := fun j =>
  if j<0 then layers d m ((-j).toNat/1048576+1) j else false

def initial (d : Nat) := encode (focus d 0) 0
def install (d : Nat) (east : Row) : Row := fun j =>
  if j<0 then control d 0 j else if j<↑(span (initial d))
    then (code (initial d)).testBit j.toNat else east (j-↑(span (initial d)))

def Armed (x : Row) (d : Nat) := Ready x (control d 0) (initial d)

def bit (x : Row) (m : Nat) := Gate.sample (run x (1048576*m))
def reg (x : Row) (d : Nat) : Nat → State
  | 0 => 0
  | m+1 => touch (mode d m) (focus d m) (reg x d m) (bit x m)

variable {x : Row} {d m n t : Nat}

theorem stable (d m i k : Nat) (j : Int) (l : j<0)
    (a : -j≤1048576*↑i) (b : -j≤1048576*↑k) :
    layers d m i j=layers d m k j := by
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

theorem released (d m : Nat) : LeftEq (control d m) (tape d m (control d (m+1))) := by
  intro j l
  rw [control,if_pos l,layers]
  apply same _ _ _ l
  intro u p q
  rw [control,if_pos q]
  exact stable _ _ _ _ _ q (by omega) (by omega)

theorem ready (d : Nat) (east : Row) : Armed (install d east) d := by
  constructor
  · intro j l
    rw [install,if_pos l]
  intro k l
  rw [install,if_neg (by omega),if_pos (by omega),Int.zero_add]
  rfl

theorem free (d : Nat) (east : Row) (j : Int) (l : 0≤j) :
    install d east (↑(span (initial d))+j)=east j := by
  rw [install,if_neg (by omega),if_neg (by omega),show
    (↑(span (initial d)):Int)+j-↑(span (initial d))=j by omega]

theorem actual (x : Row) (m : Nat) :
    bit x m=Eye.logic (run x (1048576*m+12572) 162) (run x (1048576*m+12572) 163)
      (run x (1048576*m+12572) 164) := by rw [run_add];rfl

theorem visit (g : Armed x d) (m : Nat) :
    Ready (run x (1048576*m)) (control d m) (encode (focus d m) (reg x d m)) := by
  induction m with
  | zero => exact g
  | succ m ih =>
    rw [Nat.mul_succ,run_add,reg]
    exact step (h:=mode d m) (r:=focus d m) (q:=focus d (m+1)) (s:=reg x d m)
      ⟨ih.base.trans (released d m),ih.word⟩

theorem loaded (g : Armed x d) (m : Nat) :
    Ready (run x (1048576*m)) (tape d m (control d (m+1))) (encode (focus d m) (reg x d m)) :=
  ⟨(visit g m).base.trans (released d m),(visit g m).word⟩

theorem watch (g : Armed x d) (dense : Bool) (m u : Nat) (l : u<1048576) :
    test count dense x (1048576*m+u) ↔ reg x d m=3 ∧ u=15163 := by
  have b := blank (loaded g (m+1))
  rw [Nat.mul_succ,run_add] at b
  rw [Beacon.Long.shift]
  exact detector (loaded g m) b _ l

theorem sensor (g : Armed x d) (dense : Bool) (t : Nat) :
    test count dense x t ↔ ∃m,t=1048576*m+15163 ∧ reg x d m=3 := by
  constructor
  · intro a
    obtain ⟨p,q⟩ := (watch g dense (t/1048576) (t%1048576) (by omega)).mp
      (by rw [Nat.div_add_mod];exact a)
    exact ⟨_,by omega,p⟩
  rintro ⟨m,rfl,p⟩
  exact (watch g _ _ _ (by decide)).mpr ⟨p,rfl⟩

theorem repeatMode (d m : Nat) : mode d (m+70)=mode d m := by
  unfold mode kind date
  rw [show (d+2097152*((m+70)/2))%35=(d+2097152*(m/2))%35 by omega]

theorem repeatFocus (d m : Nat) : focus d (m+70)=focus d m := by
  rw [focus,focus,repeatMode]
  unfold pin
  rw [show (m+70)%2=m%2 by omega]

theorem periodic (d m : Nat) : control d (m+70)=control d m := by
  have a (n k : Nat) : layers d (k+70) n=layers d k n := by
    induction n generalizing k with
    | zero => rfl
    | succ n ih =>
      rw [layers,layers,tape,tape,repeatMode,repeatFocus,show k+70+1=k+1+70 by omega,
        repeatFocus,ih]
  funext j
  rw [control,control,a]

def round := 1048576*70

theorem exterior (d : Nat) :
    ∃a p,0<p ∧ a+p≤limit round round ∧ Birch.Exterior (control d 0) a p := by
  have z : Armed (place (control d 0) (initial d)) d := placed _ _
  have e := (visit z 70).base
  rw [show control d 70=control d 0 from periodic d 0] at e
  apply repeating (i:=initial d) (by decide) (by unfold round;omega)
  intro j l
  rw [Fir.view,Int.sub_self,Int.zero_add]
  exact e _ l

end Rule30.TrackChime.Trio
