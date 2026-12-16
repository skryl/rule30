import Rule30.DoubleRelayBobbinTrackQuietAnchorWaveDoor

/-! A pair of independent edits to the computed cells,
one tick before the fork, implements a new input choice
without resetting any part of the return path. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Wave
open Watched.Control.Motion.Vault.Ray (walk hop readout letter Report)
open Watched.Control.Motion.Vault.Ray (hop_bit walked)
open Watched (Match)
set_option Elab.async false
open Watched.Control (build Rail Code)
open Watched.Control.FeedRail renaming shift → railShift
open HiddenTile.Ivy.Fifo (Word)
open Watched.Control hiding hop
open Watched.Control.Motion (compile)
open Watched.Control.Motion.Vault.Ray (slide wire across)
open Fork (hit toggle)

def edit (k d : Nat) (a b : Bool) (z : Nat) (r s : Bool) :=
  let j := meet k d
  hit (hit (run (row k d a b z) (depth k-1)) j s) (j+1) r

def start (k : Nat) (a b : Bool) (z : Nat) (r s : Bool) :=
  hop (mix (walk (seed k a b z) (turn k)) r s)

variable (k d : Nat) (a b : Bool) (z : Nat)
local notation "N" => depth k
local notation "X" => seed k a b z
local notation "Z" => row k d a b z
local notation "J" => meet k d
local notation "A" => portA k d
local notation "B" => portB k d
local notation "V" => law a b
variable (r s : Bool)
local notation "Y" => edit k d a b z r s
local notation "H" => start k a b z r s
local notation "Q" => law (a ^^ r) (b ^^ s)

theorem separate : (H).testBit 0=Q := by
  have l := (operands k a b z)
  have u := switch (walk X (turn k)) r s
  rw [start,hop_bit,u.1,u.2.1,u.2.2,l.1,l.2.1,l.2.2,
    show ((!b) ^^ s)= !(b ^^ s) by cases b <;> cases s <;> rfl,logic]

theorem routed :
    run Y 1=Fork.cable (Fork.budget N d) d H := by
  have p : J=↑(location (turn k) d)+1+↑(1:Nat) := by
    unfold meet Fork.source location
    rw [show N=turn k+1 from rfl]
    omega
  have q : J+1=↑(location (turn k) d)+1+↑(2:Nat) := by rw [p];omega
  rw [edit,row,show N-1=turn k from rfl,show N=turn k+1 from rfl,earlier]
  change run (hit (hit _ J s) (J+1) r) 1=_
  rw [q,p,insert,insert]
  exact advances _ _ _ (mix (walk X (turn k)) r s) (operands k a b z).1
    ((switch _ _ _).1.trans (operands k a b z).1)

theorem generated : run Y 1 J=Q := by
  rw [routed,meet,Fork.align,Fork.bit,separate]

theorem live :
    Report Y (Fork.due N d-(N-1)) Q := by
  have f := Fork.receive (routed k d a b z r s) (by unfold Fork.budget depth;omega)
  rw [separate k a b z r s] at f
  rw [show Fork.due N d-(N-1)=1+Fork.waitFor (Fork.budget N d) d by unfold Fork.due depth;omega]
  exact f

theorem west {j : Nat} (l : j≤d) : run Y (1+j) (J-↑j)=Q := by
  rw [run_add,routed,meet,Fork.align]
  have f := Fork.travel (Fork.budget N d) j (d-j) H
  rw [Nat.add_sub_of_le l,separate] at f
  exact f

theorem downstream :
    Watched.alarm.eventually Y ↔ a=r ∧ b≠s := by
  have u := live k d a b z r s
  have e : Watched.alarm.eventually Y ↔ Q=true := by
    cases h : Q <;> rw [h] at u
    · exact ⟨fun p => (u p).elim,fun p => by contradiction⟩
    exact ⟨fun _ => rfl,fun _ => ⟨_,u.1⟩⟩
  rw [e]
  cases a <;> cases b <;> cases r <;> cases s <;> decide

theorem split_outputs (p q : Bool) (pos : 0<d) :
    let t := Fork.trial N d X 1 p q
    Report t (Fork.due N d-(N+1)) (V ^^ p) ∧
      ∀i, run t i (J+1+↑i)=((walk X (N+1+i)).testBit 0 ^^ q) := by
  obtain ⟨u,v⟩ := Fork.independent (n:=N) (x:=X) p q (Nat.zero_lt_succ 0) pos
  rw [result] at u
  refine ⟨u,fun i => ?_⟩
  rw [show J+1+↑i=Fork.right N d (1+i) by unfold meet Fork.right;omega]
  exact (v i).1

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Wave
