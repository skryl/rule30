import Rule30.DoubleRelayBobbinTrackQuietAnchorForkSplit
import Rule30.WatchHeadBeaconKey

/-! The top bit of a canonical Fanout encoding occupies exactly
one physical site. Changing it preserves every lower site as well
as the update stream on the lower side of the guard. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Vane
open HiddenTile.Ivy.Fifo (Word)
open Watched.Control.Motion.Vault.Ray (Report walk)
open Counter (tap)
open HeadBeacon (status)
set_option Elab.async false

def roll (u : Word) (b : Bool) := u++[b]
def bank (u : Word) (b : Bool) := Fanout.seed (roll u b)
def position (u : Word) := tap u.length
def send (u : Word) (b : Bool) (t : Nat) := status (roll u b) u.length t

variable (u : Word) (a b : Bool)
local notation "M" => u.length
local notation "H" => position u
local notation "Z" => roll u b

theorem length : List.length Z=M+1 := by simp [roll]

theorem width : Fanout.width (List.length Z)=H+1 := by rw [length,Fanout.width];rfl

theorem read : bank u b H=b := by
  rw [bank,position,Fanout.stored _ _ (by rw [length];omega)]
  simp [roll]

theorem blank (j : Int) (l : H<j) : bank u b j=false := by
  apply Fanout.blank
  rw [width]
  omega

private theorem dial (s i : Nat) (f : i≤M) :
    Counter.dial s (roll u a) i=Counter.dial s (roll u b) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Counter.dial,Counter.dial,ih (by omega)]
    simp only [roll,List.getElem?_append_left (by omega : i<u.length)]

theorem agree (j : Int) (l : j<H) : bank u a j=bank u b j := by
  have p (c : Bool) : bank u c j=Carrier.ray Counter.one (Fanout.phase (roll u c)) j :=
    Fanout.prepared_prefix _ j (by rw [width];omega)
  rw [p,p,Fanout.phase,Fanout.phase,length,length,Counter.dial,Counter.dial,
    dial u a b _ _ (Nat.le_refl M)]
  let s := Counter.start (M+1)
  let d := Counter.dial s (roll u b) M
  have e : Carrier.ray Counter.one (s+d+2^M) j=Carrier.ray Counter.one (s+d) j :=
    ((Counter.clock M).prior.later (show Counter.ready M≤s+d from Nat.le_add_right _ _)) _
      (by unfold position at l;omega)
  dsimp only [s,d] at e
  split <;> split <;> simp only [←Nat.add_assoc,e]

theorem value (t : Nat) :
    Carrier.ray (bank u b) t H=send u b t := by
  rw [send,HeadBeacon.statusAt _ _ _ (by rw [length];omega)]
  simp only [Fanout.observe,List.getElem_ofFn]
  rfl

theorem guard (t : Nat) :
    Carrier.ray (bank u b) t (↑H-1)=false := by
  have p := (Fanout.prepared_prefix Z).after t (↑H-1) (by rw [width];omega)
  rw [←Carrier.add] at p
  have e : Counter.ready M≤Fanout.phase Z+t := by
    rw [Fanout.phase,length,Counter.start,Nat.add_sub_cancel];omega
  exact p.trans ((Counter.clock M).guard e)

theorem opposite (t : Nat) :
    send u (a ^^ b) t=(send u a t ^^ b) := by
  rw [←value,←value]
  induction t with
  | zero => simp [Carrier.ray,run,read]
  | succ t ih =>
    have p : Carrier.Agree (↑H-1) (bank u (a ^^ b)) (bank u a) :=
      fun j h => agree u _ _ j (by omega)
    rw [Carrier.advance,Carrier.advance,guard,guard,ih,p.after t _ (by omega)]
    simp [localRule,Bool.xor_assoc]

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Vane
