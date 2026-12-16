import Rule30.DoubleRelayBobbinTrackSwitchbackSkip

/-! A common source-independent west. Three equal commands rotate
the three stored values around one full cycle and leave no pulse. -/
namespace Rule30.TrackChime.Switchback.Fork.Skip
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open Routing.Op (LeftEq)
open Beacon.Long (test)
set_option Elab.async false
set_option maxHeartbeats 1500000
open ForwardLoom.B75.Diagonal (plate cut6 branch6 read6)
open Fir (view)
open Packet (Has)
open HiddenTile.Holly.Home.Sixteen (span)
open Beacon (Blank)
open Beacon.Long (Frame)
open ForwardLoom.B75.Diagonal (cut5 branch5 read5)
variable {x y : Row} {b : Bool} {i : Nibble} {n m : Nat}

def wait : Nat → Row → Row
  | 0,y => y
  | n+1,y => twisted (twisted (twisted (wait n y)))

theorem waitSame (n : Nat) {j : Int} (l : j<0)
    (q : ∀k : Int,j+66441*↑n≤k → k<0 → x k=y k) :
    wait n x j=wait n y j := by
  induction n generalizing j with
  | zero => exact q _ (by omega) l
  | succ n ih =>
    rw [wait,wait]
    apply Bridge.same _ l
    intro r a b
    apply Bridge.same _ b
    intro s e f
    apply Bridge.same _ f
    intro t u v
    apply ih v
    intro k m h
    rw [show Bridge.date rotation=22147 by rfl] at a e u
    exact q _ (by omega) h

theorem held (a : Ready x (wait n y) i) (v : Held i) :
    Ready (run x (66441*n)) y i := by
  induction n generalizing x with
  | zero => exact a
  | succ n ih =>
    rw [wait] at a
    have q := (rotate a v).1
    have r := (rotate q (moves v).2.1).1
    have s := (rotate r (moves (moves v).2.1).2.1).1
    rw [(moves v).2.2.2,←run_add,←run_add] at s
    rw [Nat.mul_succ,Nat.add_comm,run_add]
    exact ih s

theorem silent (a : Ready x (wait n y) i) (v : Held i)
    (z : Blank (run x (66441*n))) : Clip x (66441*n) (fun _=>False) := by
  induction n generalizing x with
  | zero => exact ⟨z,fun _ _ _ h=>False.elim (by omega)⟩
  | succ n ih =>
    rw [wait] at a
    obtain ⟨q,p⟩ := rotate a v
    obtain ⟨r,h⟩ := rotate q (moves v).2.1
    obtain ⟨s,k⟩ := rotate r (moves (moves v).2.1).2.1
    have u := p.append (h.append k)
    rw [(moves v).2.2.2,←run_add,←run_add] at s
    rw [Nat.mul_succ,Nat.add_comm,run_add] at z
    rw [Nat.mul_succ,Nat.add_comm]
    apply (u.append (ih s z)).rename
    intro _ _
    simp [glue]

def pre (w : Waits) (j : Nat) := 23043+66441*w j
def duration (w : Waits) (j : Nat) := pre w j+124199
def block (w : Waits) (j : Nat) (y : Row) := routed (wait (w j) (body y))

theorem support (w : Waits) (j : Nat) {u : Int} (l : u<0)
    (q : ∀k : Int,u+↑(duration w j)≤k → k<0 → x k=y k) :
    block w j x u=block w j y u := by
  apply Bridge.same _ l
  intro r p z
  apply waitSame _ z
  intro k a e
  apply bodySame e
  intro t g h
  rw [show Bridge.date route=23043 by rfl] at p
  exact q _ (by unfold duration pre;omega) h

def layers (w : Waits) (i : Nat) : Nat → Row
  | 0 => fun _=>false
  | n+1 => block w i (layers w (i+1) n)
termination_by n => n

def wire (w : Waits) (i : Nat) : Row := fun j =>
  if j<0 then layers w i ((-j).toNat/147242+1) j else false

theorem stable (w : Waits) (i n m : Nat) (j : Int) (l : j<0)
    (e : -j≤147242*↑n) (f : -j≤147242*↑m) :
    layers w i n j=layers w i m j := by
  induction n generalizing i m j with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [layers,layers]
      apply support _ _ l
      intro r p z
      unfold duration pre at p
      exact ih _ _ _ z (by omega) (by omega)

theorem installed (w : Waits) (i : Nat) :
    LeftEq (wire w i) (block w i (wire w (i+1))) := by
  intro j l
  rw [wire,if_pos l,layers]
  apply support _ _ l
  intro r p z
  unfold duration pre at p
  rw [wire,if_pos z]
  exact stable _ _ _ _ _ z (by omega) (by omega)

def Open (w : Waits) (i : Nat) (x : Row) (b : Bool) := At x b (wire w i)

theorem forward {w : Waits} {j : Nat} (a : Ready x (wire w j) i) (l : Inlet i) :
    Ready (run x (pre w j)) (body (wire w (j+1))) (routeTo i) ∧
      Clip x (pre w j) (fun _=>False) := by
  have e : Ready x (block w j (wire w (j+1))) i := ⟨a.base.trans (installed w j),a.word⟩
  unfold block at e
  obtain ⟨u,g⟩ := release e l
  have m := (enter l).2.1
  have z := held u m
  have q := (frame (o:=.prepare) z).blank
  rw [pre,run_add]
  refine ⟨z,?_⟩
  apply (g.append (silent u m q)).rename
  intro _ _
  simp [glue]

end Rule30.TrackChime.Switchback.Fork.Skip
