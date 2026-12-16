import Rule30.DoubleRelayBobbinTrackQuietAnchorReceiver
import Rule30.DoubleRelayBobbinTrackQuietFixed

/-! For any Weave table, a raw high marks exactly a stopped visit.
It locks the receiver to one phase of the same moving ray, with a
literal period determined by the command number at exhaustion. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor
open HiddenTile.Ivy
open Fifo (Word line)
open TrackBeacon (clock)
set_option Elab.async false

variable (c : Weave.Table) (w : Word)
local notation "W" => Weave.input w
local notation "X" => board W
local notation "P" => Weave.program c
local notation "V" => visit P (List.length W) X

theorem stopped (j r : Nat) :
    pulse P (List.length W) X j r=true ↔ line P W (V j)=[] := by
  change _ ↔ line P W (arrival P W (2*j))=[]
  rw [at_round,Weave.empty,exact_x,decide_eq_true_eq]

theorem locked {j r : Nat} (h : pulse P (List.length W) X j r=true) (n : Nat) :
    V (j+n)=V j := by
  have z := (stopped c w j r).mp h
  rw [visit,visit,Nat.mul_add]
  exact lock (j:=2*j) z (2*n)

theorem stationary (j r : Nat) :
    pulse P (List.length W) X j r=true ↔ V (j+1)=V j := by
  refine ⟨fun a => locked c w a 1,fun e => (stopped c w j r).mpr ?_⟩
  have f : arrival P W (2*j+2)=arrival P W (2*j) := by
    rw [←Nat.mul_succ]
    exact e
  have g := step P W (2*j+1)
  rw [f,(boundary P W (2*j)).2] at g
  exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (by
    change (line P W (arrival P W (2*j))).length≤0
    omega))

theorem persistent {j r : Nat} (h : pulse P (List.length W) X j r=true) (n s : Nat) :
    pulse P (List.length W) X (j+n) s=true := by
  rw [stopped,locked c w h]
  exact (stopped c w j r).mp h

theorem locked_date {j r : Nat} (h : pulse P (List.length W) X j r=true) (n s : Nat) :
    date P (List.length W) X (j+n) (r+s) =
      date P (List.length W) X j r + 2^(V j+3)*s := by
  simp only [date,locked c w h n,time]
  rw [Nat.pow_add,Nat.mul_assoc (2^(V j)) (2^3),Nat.add_assoc,
    ←Nat.mul_add]
  congr 2
  omega

theorem recurring {j r : Nat} (h : pulse P (List.length W) X j r=true) (n : Nat) :
    let t := date P (List.length W) X j r
    let a := clock.tap (V j+2)+(t : Int)
    let d := 2^(V j+3)*n
    run X (t+d) (a+↑d)=true := by
  have u := persistent c w h n (r+n)
  rw [pulse,locked_date c w h,locked c w h,ray] at u
  dsimp only
  rwa [Int.natCast_add,←Int.add_assoc] at u

def Reports (p : CTS.Program) (x : Row) (loss : Nat → Nat) (keep : Nat → Prop) :=
  ∃z,Left x z ∧ ∃j,keep j ∧ observe p (size z) x loss j=true

theorem reports (loss : Nat → Nat) {keep : Nat → Prop} (u : Unbounded keep) :
    Reports P X loss keep ↔ Weave.Stops c (false,w) := by
  rw [Weave.terminal]
  constructor
  · rintro ⟨z,l,j,_,e⟩
    rw [size_from_edge l,heard,decide_eq_true_eq] at e
    exact ⟨j,e⟩
  rintro ⟨j,e⟩
  obtain ⟨i,t,d⟩ := u j
  have a : pulse P (List.length W) X j 0=true := by rw [exact_x,decide_eq_true_eq,e]
  refine ⟨_,left _,i,d,?_⟩
  rw [size_from_edge (left W),observed]
  simpa only [Nat.add_sub_of_le t] using persistent c w a (i-j) (slot loss i)

theorem script {n : Nat} (p : Script.Table n) (s : Script.State n)
    (loss : Nat → Nat) {keep : Nat → Prop} (u : Unbounded keep) :
    Reports Script.source (board (Script.input p s)) loss keep ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (reports (machine Script.payload).compile (Script.word p s) loss u).trans (Script.fixed p s)

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor
