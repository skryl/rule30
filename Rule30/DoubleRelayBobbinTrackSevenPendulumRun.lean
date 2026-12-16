import Rule30.DoubleRelayBobbinTrackSevenPendulumSlot

/-! A seven-turn western schedule. The preparation is independent
of the eastern continuation. The second stage reports only once. -/
namespace Rule30.TrackChime.Seven.Pendulum
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open ForwardLoom.B75.Diagonal (data enable agrees)
open Wheel (Phase phase)
open Spare (State)
open Beacon.Long (test count)
set_option Elab.async false
set_option maxHeartbeats 2000000
open Routing.Op (LeftEq)
open HiddenTile.Holly.Home.Sixteen (place placed repeating limit)
open Wheel (round)

def tape (p q : Nat) (m : Nat) := slot p q (phase m)
def layers (p q : Nat) (m : Nat) : Nat → Row
  | 0 => fun _ => false
  | k+1 => tape p q m (layers p q (m+1) k)

def control (p q : Nat) (m : Nat) : Row := fun j =>
  if j<0 then layers p q m ((-j).toNat/1048576+1) j else false

def install (p q : Nat) (east : Row) : Row := fun j =>
  if j<0 then control p q 0 j else if j<↑(Holly.Home.Sixteen.span (codeOf 0))
    then (code (codeOf 0)).testBit j.toNat else east (j-↑(Holly.Home.Sixteen.span (codeOf 0)))

def Armed (p q : Nat) (x : Row) := Ready x (control p q 0) (codeOf 0)
def scan (p q : Nat) (u : Nat → Bool) : Nat → State
  | 0 => 0
  | n+1 => update p q (phase n) (scan p q u n) (u n)

abbrev reg (p q : Nat) (x : Row) := scan p q (data x)
variable {p q : Nat} {x : Row} {m n t : Nat}

theorem stable (m i k : Nat) (j : Int) (l : j<0)
    (a : -j≤1048576*↑i) (b : -j≤1048576*↑k) :
    layers p q m i j=layers p q m k j := by
  induction i generalizing m k j with
  | zero => omega
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [layers,layers]
      apply slotSame _ _ _ l
      intro u hj ne
      exact ih _ _ _ ne (by omega) (by omega)

theorem released (m : Nat) : LeftEq (control p q m) (tape p q m (control p q (m+1))) := by
  intro j l
  rw [control,if_pos l,layers]
  apply slotSame _ _ _ l
  intro u hj ne
  rw [control,if_pos ne]
  exact stable (p:=p) (q:=q) _ _ _ _ ne (by omega) (by omega)

theorem ready (p q : Nat) (east : Row) : Armed p q (install p q east) := by
  constructor
  · intro j l
    rw [install,if_pos l]
  intro k l
  rw [install,if_neg (by omega),if_pos (by omega),Int.zero_add]
  rfl

theorem free (p q : Nat) (east : Row) (j : Int) (l : 0≤j) :
    install p q east (28+j)=east j := by
  change install p q east (↑(Holly.Home.Sixteen.span (codeOf 0))+j)=east j
  rw [install,if_neg (by omega),if_neg (by omega),show
    (↑(Holly.Home.Sixteen.span (codeOf 0)):Int)+j-↑(Holly.Home.Sixteen.span (codeOf 0))=j by omega]

theorem visit (g : Armed p q x) (m : Nat) :
    Ready (run x (1048576*m)) (control p q m) (codeOf (reg p q x m)) := by
  induction m with
  | zero => exact g
  | succ m ih =>
    rw [Nat.mul_succ,run_add,reg,scan,data,run_add]
    exact physical (a:=p) (b:=q) (r:=phase m) (s:=reg p q x m) ⟨ih.base.trans (released (p:=p) (q:=q) m),ih.word⟩

theorem loaded (g : Armed p q x) (m : Nat) :
    Ready (run x (1048576*m)) (tape p q m (control p q (m+1))) (codeOf (reg p q x m)) :=
  ⟨(visit g m).base.trans (released (p:=p) (q:=q) m),(visit g m).word⟩

theorem service (g : Armed p q x) (m : Nat) :
    enable x m=Spare.request layout 0 (reg p q x m) := by
  rw [enable,run_add]
  exact (Spare.line (p:=layout) (r:=0) (s:=reg p q x m) (loaded g m)).2

theorem sampled (g : Armed p q x) (m : Nat) :
    data x m=(enable x m && ForwardLoom.B75.Diagonal.read (run x (1048576*m))
      (codeOf (reg p q x m))) := by
  rw [data,run_add,service g]
  exact (Spare.line (p:=layout) (r:=0) (s:=reg p q x m) (loaded g m)).1.trans
    (Spare.label_ok _ _).2.1

theorem watch (g : Armed p q x) (dense : Bool) (m u : Nat) (l : u<1048576) :
    test count dense x (1048576*m+u) ↔ reg p q x m=4 ∧ u=15679 := by
  have b := blank (loaded g (m+1))
  rw [Nat.mul_succ,run_add] at b
  rw [Beacon.Long.shift]
  exact detector (loaded g m) b _ l

theorem sensor (g : Armed p q x) (dense : Bool) (t : Nat) :
    test count dense x t ↔ ∃m,t=1048576*m+15679 ∧ reg p q x m=4 := by
  constructor
  · intro a
    obtain ⟨p,q⟩ := (watch g dense (t/1048576) (t%1048576) (by omega)).mp
      (by rw [Nat.div_add_mod];exact a)
    exact ⟨_,by omega,p⟩
  rintro ⟨m,rfl,p⟩
  exact (watch g _ _ _ (by decide)).mpr ⟨p,rfl⟩


theorem periodic (m : Nat) : control p q (m+7)=control p q m := by
  have a (n k : Nat) : layers p q (k+7) n=layers p q k n := by
    induction n generalizing k with
    | zero => rfl
    | succ n ih =>
      rw [layers,layers,tape,tape,Wheel.repeatPhase,show k+7+1=k+1+7 by omega,ih]
  funext j
  rw [control,control,a]



theorem exterior (p q : Nat) :
    ∃a z,0<z ∧ a+z≤limit round round ∧ Birch.Exterior (control p q 0) a z := by
  have z : Armed p q (place (control p q 0) (codeOf 0)) := placed _ _
  have e := (visit z 7).base
  rw [show control p q 7=control p q 0 from periodic (p:=p) (q:=q) 0] at e
  apply repeating (i:=codeOf 0) (by decide) (by unfold round;omega)
  intro j l
  rw [Fir.view,Int.sub_self,Int.zero_add]
  exact e _ l

end Rule30.TrackChime.Seven.Pendulum
