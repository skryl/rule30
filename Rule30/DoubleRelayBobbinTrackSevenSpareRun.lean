import Rule30.DoubleRelayBobbinTrackSevenSpareSlot

/-! Periodic western control. On the same column, both bypasses give
00. The fixed all-tick detector distinguishes them at every turn. -/
namespace Rule30.TrackChime.Seven.Spare
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open ForwardLoom.B75.Diagonal (data enable agrees)
open Wheel (Phase phase date)
open Beacon.Long (test count)
set_option Elab.async false
set_option maxHeartbeats 2000000
open Routing.Op (LeftEq)
open HiddenTile.Holly.Home.Sixteen (place placed repeating limit)
open Wheel (round)

def tape (p : Program) (m : Nat) := slot p (phase m) (phase (m+1))
def layers (p : Program) (m : Nat) : Nat → Row
  | 0 => fun _ => false
  | k+1 => tape p m (layers p (m+1) k)

def control (p : Program) (m : Nat) : Row := fun j =>
  if j<0 then layers p m ((-j).toNat/1048576+1) j else false

def install (p : Program) (east : Row) : Row := fun j =>
  if j<0 then control p 0 j else if j<↑(Holly.Home.Sixteen.span (encode p (phase 0) 0))
    then (code (encode p (phase 0) 0)).testBit j.toNat else east (j-↑(Holly.Home.Sixteen.span (encode p (phase 0) 0)))

def Armed (p : Program) (x : Row) := Ready x (control p 0) (encode p (phase 0) 0)
def scan (p : Program) (u : Nat → Bool) : Nat → State
  | 0 => 0
  | n+1 => p.next (phase n) (scan p u n) (u n)

abbrev reg (p : Program) (x : Row) := scan p (data x)
variable {p : Program} {x : Row} {m n t : Nat}

theorem stable (m i k : Nat) (j : Int) (l : j<0)
    (a : -j≤1048576*↑i) (b : -j≤1048576*↑k) :
    layers p m i j=layers p m k j := by
  induction i generalizing m k j with
  | zero => omega
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [layers,layers]
      apply slotSame _ _ _ l
      intro u hj q
      exact ih _ _ _ q (by omega) (by omega)

theorem released (m : Nat) : LeftEq (control p m) (tape p m (control p (m+1))) := by
  intro j l
  rw [control,if_pos l,layers]
  apply slotSame _ _ _ l
  intro u hj q
  rw [control,if_pos q]
  exact stable (p:=p) _ _ _ _ q (by omega) (by omega)

theorem ready (p : Program) (east : Row) : Armed p (install p east) := by
  constructor
  · intro j l
    rw [install,if_pos l]
  intro k l
  rw [install,if_neg (by omega),if_pos (by omega),Int.zero_add]
  rfl

theorem free (p : Program) (east : Row) (j : Int) (l : 0≤j) :
    install p east (↑(Holly.Home.Sixteen.span (encode p (phase 0) 0))+j)=east j := by
  rw [install,if_neg (by omega),if_neg (by omega),show
    (↑(Holly.Home.Sixteen.span (encode p (phase 0) 0)):Int)+j-↑(Holly.Home.Sixteen.span (encode p (phase 0) 0))=j by omega]

theorem visit (g : Armed p x) (m : Nat) :
    Ready (run x (1048576*m)) (control p m) (encode p (phase m) (reg p x m)) := by
  induction m with
  | zero => exact g
  | succ m ih =>
    rw [Nat.mul_succ,run_add,reg,scan,data,run_add]
    exact step (p:=p) (r:=phase m) (q:=phase (m+1)) (s:=reg p x m) ⟨ih.base.trans (released (p:=p) m),ih.word⟩

theorem loaded (g : Armed p x) (m : Nat) :
    Ready (run x (1048576*m)) (tape p m (control p (m+1))) (encode p (phase m) (reg p x m)) :=
  ⟨(visit g m).base.trans (released (p:=p) m),(visit g m).word⟩

theorem service (g : Armed p x) (m : Nat) :
    enable x m=request p (phase m) (reg p x m) := by
  rw [enable,run_add]
  exact (line (loaded g m)).2

theorem sampled (g : Armed p x) (m : Nat) :
    data x m=(enable x m && ForwardLoom.B75.Diagonal.read (run x (1048576*m))
      (encode p (phase m) (reg p x m))) := by
  rw [data,run_add,service g]
  exact (line (loaded g m)).1.trans (label_ok _ _).2.1

theorem watch (g : Armed p x) (dense : Bool) (m u : Nat) (l : u<1048576) :
    test count dense x (1048576*m+u) ↔ reg p x m=4 ∧ u=15679 := by
  have b := blank (loaded g (m+1))
  rw [Nat.mul_succ,run_add] at b
  rw [Beacon.Long.shift]
  exact detector (loaded g m) b _ l

theorem sensor (g : Armed p x) (dense : Bool) (t : Nat) :
    test count dense x t ↔ ∃m,t=1048576*m+15679 ∧ reg p x m=4 := by
  constructor
  · intro a
    obtain ⟨p,q⟩ := (watch g dense (t/1048576) (t%1048576) (by omega)).mp
      (by rw [Nat.div_add_mod];exact a)
    exact ⟨_,by omega,p⟩
  rintro ⟨m,rfl,p⟩
  exact (watch g _ _ _ (by decide)).mpr ⟨p,rfl⟩


theorem periodic (m : Nat) : control p (m+7)=control p m := by
  have a (n k : Nat) : layers p (k+7) n=layers p k n := by
    induction n generalizing k with
    | zero => rfl
    | succ n ih =>
      rw [layers,layers,tape,tape,Wheel.repeatPhase,show k+7+1=k+1+7 by omega,Wheel.repeatPhase,ih]
  funext j
  rw [control,control,a]



theorem exterior (p : Program) :
    ∃a z,0<z ∧ a+z≤limit round round ∧ Birch.Exterior (control p 0) a z := by
  have z : Armed p (place (control p 0) (encode p (phase 0) 0)) := placed _ _
  have e := (visit z 7).base
  rw [show control p 7=control p 0 from periodic (p:=p) 0] at e
  apply repeating (i:=encode p (phase 0) 0) (by decide) (by unfold round;omega)
  intro j l
  rw [Fir.view,Int.sub_self,Int.zero_add]
  exact e _ l

end Rule30.TrackChime.Seven.Spare
