import Rule30.QueueDialDepthWrites

/-! The source empties on a real authenticated visit before every natural alarm. The receiver simply monitors one site. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Depth
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare (bit Base same)
open Flare.Focus.Path (state live plus successor)
open Binary (age parse Move elapsed)
open Flare.Mill (trace double splice)
open Flare.Mill.Socket (Hit Quiet)
set_option maxRecDepth 4096

open ForwardLoom.Bobbin (X Y source)
open ForwardLoom.Bobbin.Fifo (letters children)
open ForwardLoom.Bobbin.Fifo.Depth (tree)
open Copper.Loom (joined)
open Seal (Layout)
open Flare.Mill.Socket (deadline)
local notation "bob" => ForwardLoom.Bobbin.source
local notation "steps" => HiddenTile.Ivy.Fifo.line bob
local notation "loadXY" => ForwardLoom.Bobbin.Fifo.load
set_option maxHeartbeats 500000


private theorem earliest (x : Word) (k : Nat) (h : steps x k=[]) :
    ∃s,s≤k ∧ live bob x s ∧ steps x s=[] := by
  induction k with
  | zero => exact ⟨0,by omega,fun i l => False.elim (by omega),h⟩
  | succ k ih =>
    by_cases y : steps x k=[]
    · obtain ⟨s,e,g,z⟩ := ih y
      exact ⟨s,by omega,g,z⟩
    refine ⟨_,Nat.le_refl _,?_,h⟩
    intro i l d
    have u := ForwardLoom.Bobbin.blank x i (k-i) d
    rw [Nat.add_sub_of_le (by omega)] at u
    exact y u

theorem clockBound (u : Word) (s : Nat) (h : steps (loadXY u) s=[]) (l : s≤10*count u) :
    (map u).visit s≤budget u := by
  change pace u*(age s (steps (loadXY u) s)-age 0 (loadXY u))≤pace u*2^(10*count u+3)
  rw [h,age,show Binary.body []=0 from rfl,Nat.pow_add _ _ 3]
  apply Nat.mul_le_mul_left
  have a : 2^s≤2^(10*count u) := Nat.pow_le_pow_right (by decide) l
  rw [show 2^3=8 by decide]
  omega

theorem late (u : Word) : budget u<report u := by
  unfold report index left right offset Flare.Mill.Socket.deadline
  omega

theorem stopped (i : Nat) :
    let u := joined i i
    ∃s, live bob (loadXY u) s ∧ steps (loadXY u) s=[] ∧ (map u).visit s<report u := by
  intro u
  obtain ⟨k,e,g⟩ := Copper.Loom.emptyBy i
  obtain ⟨s,l,b,z⟩ := earliest _ k g
  have h : s≤10*count u := by
    unfold u
    rw [span,shapeXY]
    unfold Flare.Drift.Meet.trial at e
    omega
  exact ⟨s,b,z,Nat.lt_of_le_of_lt (clockBound u s z h) (late u)⟩

def emptyVisit (u : Word) (s : Nat) :=
  live bob (loadXY u) s ∧ parse (map u).runner (raw bob).length
    (frame (map u).board ((map u).visit s)) s []=true

theorem parsed (u : Word) (s : Nat) (l : live bob (loadXY u) s) :
    emptyVisit u s ↔ steps (loadXY u) s=[] := by
  rw [emptyVisit,and_iff_right l]
  exact (((map u).parseAt _ l).2 s []).trans ((and_iff_right rfl).trans eq_comm)

theorem observation (i j : Nat) :
    let u := joined i j
    (∃s,emptyVisit u s ∧ (map u).visit s<report u) ↔ stop u := by
  intro u
  constructor
  · rintro ⟨s,h,_⟩
    exact ⟨s,(parsed u s h.1).mp h⟩
  intro h
  have e : i=j := (Copper.Loom.separated i j).mp h
  subst j
  obtain ⟨s,l,b,z⟩ := stopped i
  exact ⟨s,(parsed _ _ l).mpr b,z⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Depth
