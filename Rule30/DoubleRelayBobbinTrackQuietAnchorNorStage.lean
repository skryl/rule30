import Rule30.DoubleRelayBobbinTrackQuietAnchorNorSource

/-! Each visit is a raw physical gate. After any prefix
the operand and the current register can both be changed
without updating the continuation or the detector. -/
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


theorem advanced (k : Nat) (a b : Bool) (z : Nat) (u v : Word) :
    run (row k (u++v) a b z) (depth k+u.length)=
    chain (budget (depth k) (u++v).length) v (payload u (walk (seed k a b z) (depth k))) := by
  rw [run_add,loaded,moves]

theorem read (k : Nat) (a b : Bool) (z : Nat) (u v : Word) :
    run (row k (u++v) a b z) (depth k+u.length) (Wave.meet k (u++v).length-↑u.length)=
      eval u (law a b) := by
  rw [advanced,aligned,address,bit,(sends _ _).2,Wave.result]

def change (x : Row) (j : Int) (r s : Bool) := Fork.hit (Fork.hit x j s) (j-1) r

variable (k : Nat) (a b : Bool) (z : Nat) (u : Word) (c : Bool) (v : Word)
local notation "N" => depth k
local notation "X" => seed k a b z
local notation "W" => u++c::v
local notation "Z" => row k (W) a b z
local notation "B" => budget N (List.length W)
local notation "J" => Wave.meet k (List.length W)
local notation "H" => payload u (walk X N)
local notation "I" => N+u.length
local notation "Q" => eval u (law a b)

theorem visit :
    run Z (I) ((J-↑u.length)-2)=true ∧ run Z (I) ((J-↑u.length)-1)=c ∧ run Z (I) (J-↑u.length)=Q ∧
    run Z (I+1) ((J-↑u.length)-1)=gate c Q := by
  rw [run_add _ (I) 1,advanced,aligned,address,tag,(sends _ _).2,Wave.result]
  obtain ⟨e,f,g⟩ := pins B H c v
  rw [(sends _ _).2,Wave.result] at g
  exact ⟨e,f,g,rfl⟩

theorem altered (r s : Bool) :
    let y := change (run Z (I)) (J-↑u.length) r s
    let q := gate (c ^^ r) (Q ^^ s)
    run y 1 ((J-↑u.length)-1)=q ∧
      Report y (due N (W).length-(I)) (eval v q) := by
  dsimp only
  rw [advanced,aligned,address]
  change run (revise B H c v r s) 1 (cell B (c::v)-1)=_ ∧
    Report (revise B H c v r s) _ _
  have f : v.length+1+560≤B := by
    rw [Fork.budget,List.length_append,List.length_cons]
    omega
  have h := decision B H c v r s f
  rw [(sends _ _).2,Wave.result] at h
  refine ⟨?_,?_⟩
  · rw [replacement,show cell B (c::v)=cell B ((c ^^ r)::v) by
      rw [cell,cell,(size _).1,(size _).1,List.length_cons,List.length_cons],
      tag,Fork.toggle_bit,if_pos rfl,(sends _ _).2,Wave.result]
  rw [show due N (W).length-(I)=Fork.waitFor B (v.length+1) by
    unfold Fork.due Fork.waitFor;rw [List.length_append,List.length_cons];omega]
  exact h

theorem outcomes (r s : Bool) :
    ∃p q,let y := change (run Z (I)) (J-↑u.length) p q
         run y 1 ((J-↑u.length)-1)=gate r s ∧
           Report y (due N (W).length-(I)) (eval v (gate r s)) := by
  refine ⟨c ^^ r,Q ^^ s,?_⟩
  have e : ∀p q : Bool,(p ^^ (p ^^ q))=q := by decide
  simpa only [e] using altered k a b z u c v (c ^^ r) (Q ^^ s)

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Nor
