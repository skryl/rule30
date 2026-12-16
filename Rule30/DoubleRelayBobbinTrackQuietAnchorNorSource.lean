import Rule30.DoubleRelayBobbinTrackQuietAnchorNorRail

/-! At tick 16+4k a two-input decision from the original
isolated sites reaches a westward command list. The command list
is arbitrary. The entire western controller is independent of
both remote inputs and all other upper data. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Nor
open Watched.Control
open Watched.Control.Motion
open Watched.Control.Motion.Vault
open Watched.Control.Motion.Vault.Ray (walk wire Report)
open Watched.Control.FeedRail renaming shift → railShift
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
open Wave (depth seed law turn)
open Fork (budget due origin extent)

def west (k : Nat) (u : Word) :=
  wire 2 (depth k) (compile (program u) (Fork.back (budget (depth k) u.length)))
def row (k : Nat) (u : Word) (a b : Bool) (z : Nat) :=
  railShift (origin (depth k) u.length) (build (west k u) (seed k a b z))
def encoding (k : Nat) (u : Word) (x : Code Nat) := FeedRail.encoding
  (fun _ => origin (depth k) u.length) (fun _ => extent (depth k) u.length)
  (fun _ => west k u) x

variable (k : Nat) (u : Word) (a b : Bool) (z : Nat)
local notation "N" => depth k
local notation "X" => seed k a b z
local notation "Z" => row k u a b z
local notation "B" => budget N u.length
local notation "J" => Wave.meet k u.length
local notation "Y" => walk X N
local notation "Q" => law a b

theorem fixed (even : u.length%2=0) : FeedRail.Ground (west k u) (extent N u.length) := by
  have h := Motion.tail (Motion.final_ground B []) (program u)
  have q : N%2=0 := by unfold depth Wave.sweep;omega
  rw [Motion.parity,(size _).2,show decide ((u.length+560)%2=1)=decide (N%2=1) by
    simp only [decide_eq_decide];omega] at h
  rw [Fork.extent,show reach (Fork.cmd u.length)=reach (program u) by
    simp only [reach,Motion.parity,(Fork.size _).1,(Fork.size _).2,(size _).1,(size _).2]]
  exact Ray.wall N h (by unfold Motion.distance Twelve.Guard.countFor;omega) _

theorem encoded (x : Code Nat) (w : Word) (h : x w=X) (even : u.length%2=0) :
    (encoding k u x).row w=Z := by
  rw [encoding,FeedRail.encoded _ _ _ _ _ (fixed k u even),h]
  rfl

theorem pins0 (i : Nat) : Z (Fork.source N u.length+↑i)=(X).testBit i := by
  rw [row,Fork.source,railShift,show ∀v : Nat,(↑v:Int)+1+↑i-↑v=1+↑i by intros;omega]
  exact Watched.Control.right _ _ _

theorem source : Z (Wave.portA k u.length)=a ∧ Z (Wave.portB k u.length)=b := by
  have h := Wave.positions_raw k u.length a b z
  rw [Wave.portA,Wave.portB,pins0,pins0]
  rw [Wave.portA,Wave.portB,Wave.pins,Wave.pins] at h
  exact h.2

theorem high (t i : Nat) :
    run Z t (Fork.source N u.length+↑i+↑t)=(walk X t).testBit i := by
  rw [row,FeedRail.moved,railShift,Fork.source,
    show (↑(origin N u.length):Int)+1+↑i+↑t-↑(origin N u.length)=1+↑i+↑t by omega]
  exact Ray.above _ _ _ _

theorem contact :
    run Z (N-1) (J-1)=true ∧ run Z (N-1) J= !b ∧ run Z (N-1) (J+1)=a ∧ run Z N J=Q := by
  have g (i : Nat) : run Z (N-1) (J-1+↑i)=(walk X (Wave.turn k)).testBit i := by
    rw [show N-1=Wave.turn k from rfl,
      show J-1+↑i=Fork.source N u.length+↑i+↑(Wave.turn k) by unfold Wave.meet depth Wave.turn;omega]
    exact high _ _ _ _ _ _ _
  obtain ⟨v,l,p⟩ := Wave.operands k a b z
  refine ⟨?_,?_,?_,?_⟩
  · simpa using (g 0).trans v
  · simpa using (g 1).trans l
  · rw [show J+1=J-1+↑(2:Nat) by omega,g,p]
  rw [Wave.meet,show Fork.source N u.length+↑N=Fork.source N u.length+↑(0:Nat)+↑N by omega]
  exact (high _ _ _ _ _ _ _).trans (Wave.result k a b z)

theorem aligned : J=cell B u := by
  rw [Wave.meet,Fork.align,Fork.tip,cell,(Fork.size _).1,(size _).1]

theorem loaded : run Z N=chain B u Y := by
  have w : west k u=wire X N (compile (program u) (Fork.back B)) :=
    Ray.common (fun i l => (Wave.plain i).trans (Wave.blank_history k a b z i l).symm) _
  rw [row,FeedRail.moved,w,flat,show Motion.width (program u)=Motion.width (Fork.cmd u.length)
    by rw [(size _).1,(Fork.size _).1],←Fork.large]
  funext i
  rw [railShift,railShift]
  have g := congrFun (Ray.across X N (compile (program u) (Fork.back B)))
    (i-↑(origin N u.length+N:Nat))
  rw [Diagonal.Packets.Ground.right,
    show i-↑(origin N u.length+N:Nat)+↑N=i-↑(origin N u.length) by omega] at g
  exact g

theorem report : Report Z (due N u.length) (eval u Q) := by
  rw [←Wave.result k a b z]
  exact signal (loaded k u a b z) (Nat.le_refl _)

theorem verdict : Watched.alarm.eventually Z ↔ eval u Q=true := by
  have e := report k u a b z
  cases t : eval u Q <;> rw [t] at e
  · exact ⟨fun p => (e p).elim,fun p => by contradiction⟩
  exact ⟨fun _ => rfl,fun _ => ⟨_,e.1⟩⟩

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Nor
