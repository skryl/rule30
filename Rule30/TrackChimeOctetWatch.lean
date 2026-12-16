import Rule30.TrackChimeOctetSlot

/-! One 70-subslot control period, with a raw parity change after
every period. Only even 2^21-tick blocks may admit eastern data. -/
namespace Rule30.TrackChime.Octet
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready span code place placed repeating limit)
open Routing.Op (LeftEq)
open Trio (State)
open Beacon.Long (test count)
set_option Elab.async false
set_option maxHeartbeats 1600000

def idle (m : Nat) := decide (m/2%2=1)
def toggle (m : Nat) := decide (m%2=1)
def mode (m : Nat) := Trio.mode 0 m
def focus (m : Nat) := Trio.focus 0 m
def tape (m : Nat) := slot (mode m) (focus m) (focus (m+1)) (toggle m)

def layers (m : Nat) : Nat → Row
  | 0 => fun _ => false
  | k+1 => tape m (layers (m+1) k)

def control (m : Nat) : Row := fun j =>
  if j<0 then layers m ((-j).toNat/1048576+1) j else false

def initial := encode (focus 0) false 0
def install (east : Row) : Row := fun j =>
  if j<0 then control 0 j else if j<38
    then (code initial).testBit j.toNat else east (j-38)

def Armed (x : Row) := Ready x (control 0) initial

def bit (x : Row) (m : Nat) := sample (run x (1048576*m))
def reg (x : Row) : Nat → State
  | 0 => 0
  | m+1 => touch (mode m) (focus m) (idle m) (reg x m) (bit x m)

variable {x : Row} {m n t : Nat}

theorem live (m : Nat) : focus m≠3 := by
  unfold focus Trio.focus Trio.pin
  split
  · decide
  split <;> decide

theorem advance (m : Nat) : (idle m ^^ toggle m)=idle (m+1) := by
  unfold idle toggle
  have c : m%4=0 ∨ m%4=1 ∨ m%4=2 ∨ m%4=3 := by omega
  rcases c with c|c|c|c <;>
    repeat' first | rw [decide_eq_true (by omega)] | rw [decide_eq_false (by omega)] | rfl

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
      apply slotSame _ _ _ _ l
      intro u p q
      exact ih _ _ _ q (by omega) (by omega)

theorem released (m : Nat) : LeftEq (control m) (tape m (control (m+1))) := by
  intro j l
  rw [control,if_pos l,layers]
  apply slotSame _ _ _ _ l
  intro u p q
  rw [control,if_pos q]
  exact stable _ _ _ _ q (by omega) (by omega)

theorem ready (east : Row) : Armed (install east) := by
  constructor
  · intro j l
    rw [install,if_pos l]
  intro k l
  have u : Holly.Home.Sixteen.span initial≤38 := by decide +kernel
  rw [install,if_neg (by omega),if_pos (by omega),Int.zero_add]
  rfl

theorem free (east : Row) (j : Int) (l : 38≤j) :
    install east j=east (j-38) := by rw [install,if_neg (by omega),if_neg (by omega)]

theorem actual (x : Row) (m : Nat) :
    bit x m=Eye.logic (run x (1048576*m+13732) 278) (run x (1048576*m+13732) 279)
      (run x (1048576*m+13732) 280) := by rw [run_add];rfl

theorem visit (g : Armed x) (m : Nat) :
    Ready (run x (1048576*m)) (control m) (encode (focus m) (idle m) (reg x m)) := by
  induction m with
  | zero => exact g
  | succ m ih =>
    rw [Nat.mul_succ,run_add,reg,←advance]
    exact step (h:=mode m) (r:=focus m) (q:=focus (m+1)) (d:=idle m) (change:=toggle m)
      (s:=reg x m) (live m) ⟨ih.base.trans (released m),ih.word⟩

theorem loaded (g : Armed x) (m : Nat) :
    Ready (run x (1048576*m)) (tape m (control (m+1))) (encode (focus m) (idle m) (reg x m)) :=
  ⟨(visit g m).base.trans (released m),(visit g m).word⟩

theorem requested (g : Armed x) (m : Nat) :
    asked x m ↔ idle m=false ∧ reg x m=focus m :=
  (enabled (loaded g m)).trans (request _ _ _ (live m))

theorem watch (g : Armed x) (dense : Bool) (m u : Nat) (l : u<1048576) :
    test count dense x (1048576*m+u) ↔ (idle m=false ∧ reg x m=3) ∧ u=16671 := by
  have b := blank (loaded g (m+1))
  rw [Nat.mul_succ,run_add] at b
  rw [Beacon.Long.shift]
  exact detector (loaded g m) b _ l

theorem sensor (g : Armed x) (dense : Bool) (t : Nat) :
    test count dense x t ↔ ∃m,t=1048576*m+16671 ∧ idle m=false ∧ reg x m=3 := by
  constructor
  · intro a
    obtain ⟨p,q⟩ := (watch g dense (t/1048576) (t%1048576) (by omega)).mp
      (by rw [Nat.div_add_mod];exact a)
    exact ⟨_,by omega,p⟩
  rintro ⟨m,rfl,p⟩
  exact (watch g _ _ _ (by decide)).mpr ⟨p,rfl⟩

theorem periodic (m : Nat) : control (m+70)=control m := by
  have a (n k : Nat) : layers (k+70) n=layers k n := by
    induction n generalizing k with
    | zero => rfl
    | succ n ih =>
      rw [layers,layers,tape,tape,mode,focus,focus,Trio.repeatMode,Trio.repeatFocus,
          show k+70+1=k+1+70 by omega,Trio.repeatFocus,ih,toggle,
          show (k+70)%2=k%2 by omega]
      rfl
  funext j
  rw [control,control,a]

theorem exterior :
    ∃a p,0<p ∧ a+p≤limit 73400320 73400320 ∧ Birch.Exterior (control 0) a p := by
  have z : Armed (place (control 0) initial) := placed _ _
  have e := (visit z 70).base
  rw [show control 70=control 0 from periodic 0] at e
  apply repeating (i:=initial) (by decide) (by decide)
  intro j l
  rw [Fir.view,Int.sub_self,Int.zero_add]
  exact e _ l

end Rule30.TrackChime.Octet
