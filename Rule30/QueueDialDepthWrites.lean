import Rule30.QueueDialDepthGate

/-! Every branch has made at least one real append per original record plus a generated one before the decision. -/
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


def writes (x : Word) : Nat → Nat
  | 0 => 0
  | k+1 => writes x k+((steps x k).headD false).toNat

theorem lengths (j : Nat) : 1≤(HiddenTile.Ivy.Fifo.table bob j).length ∧
    (HiddenTile.Ivy.Fifo.table bob j).length≤5 := by
  let i : Fin 5 := ⟨j%5,by omega⟩
  exact (by decide +kernel : ∀a : Fin 5,1≤(ForwardLoom.Bobbin.source.rules a).length ∧ (ForwardLoom.Bobbin.source.rules a).length≤5) i

theorem cost (x : Word) (i : Nat) (l : live bob x i) :
    (steps x i).length+i≤x.length+5*writes x i := by
  induction i with
  | zero => simp [writes];exact Nat.le_refl _
  | succ i ih =>
    have g := ih (fun j p => l j (by omega))
    have d := (lengths i).2
    have u : steps x i≠[] := l i (by omega)
    obtain ⟨b,v,e⟩ := List.exists_cons_of_ne_nil u
    rw [e,List.length_cons] at g
    rw [HiddenTile.Ivy.Fifo.tick,writes,e]
    cases b <;> simp [HiddenTile.Ivy.Fifo.takeOne,List.headD] <;> omega

theorem many (v : Word) :
    let u := false::true::v
    u.length+1≤writes (loadXY u) (opening u) := by
  intro u
  have a := cost (loadXY u) (opening u) (fun i h => active v i (Nat.lt_succ_of_lt h))
  have b : steps (loadXY u) (opening u)=true::rest v := before _
  have c : opening u+(true::rest v).length=2*count u := (widths _).1
  rw [b,←count] at a
  have := span u
  omega

theorem executed (i j : Nat) :
    let u := joined i j
    let k := opening u
    live bob (loadXY u) (k+1) ∧ u.length+1≤writes (loadXY u) k ∧
    (map u).visit k<delay u ∧ enters u<(map u).visit (k+1) ∧
    ∃v, steps (loadXY u) k=true::v ∧ steps (loadXY u) (k+1)=v++X := by
  dsimp only
  obtain ⟨v,e⟩ := leadingPair i j
  rw [e]
  exact ⟨active v,many v,(window v).1,(window v).2,rest v,before v,following v⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Depth
