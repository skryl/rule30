import Rule30.DoubleRelayBobbinTrackSoloDriftPad

/-! One edit of the real, earlier moving head at its emission reaches the fixed observation site at precisely the later data aperture. This cuts the entire stationary reporting stream even when the edit predates arming. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Queue.Diagonal (Column column)
set_option Elab.async false

namespace Drift
open Locator.Probe (east field)
open Retry.Sparse hiding answer prior date

/-- At time E alter exactly the cell on the ray which reaches
site zero at K. Resume unmodified Rule 30 immediately afterwards. -/
def change (x : Row) (E K t : Nat) :=
  if t<E then run x t else run (Queue.Flare.Copy.flip (run x E) (↑E-↑K)) (t-E)

theorem single (x : Row) (E K : Nat) (i : Int) :
    change x E K E i≠run x E i ↔ i=↑E-↑K := by
  simp [change,Queue.Flare.Copy.flip,run]

theorem reaches (x : Row) {E K : Nat} (l : E≤K) :
    (∀t<K,change x E K t 0=run x t 0) ∧ change x E K K 0≠run x K 0 := by
  let y := Queue.Flare.Copy.flip (run x E) (↑E-↑K)
  have h : Rightmost y (run x E) (↑E-↑K) := by
    have r : y=change x E K E := by simp [change,y,run]
    rw [r]
    exact ⟨(single ..).mpr rfl,fun i z => Decidable.byContradiction
      (fun q => (Int.ne_of_gt z) ((single ..).mp q))⟩
  constructor
  · intro t g
    rw [change]
    split
    · rfl
    next a =>
      have b := (h.after (t-E)).2 0 (by omega)
      rwa [←run_add,Nat.add_sub_of_le (by omega : E≤t)] at b
  have z := (h.after (K-E)).1
  rw [←run_add,Nat.add_sub_of_le l,show (↑E:Int)-↑K+↑(K-E:Nat)=0 by omega] at z
  rw [change,if_neg (by omega)]
  exact z

def sent (p : CTS.Program) (w : Word) (n : Nat) :=
  Queue.stamp p w+emission p w n .head

def arrives (p : CTS.Program) (d : Nat) (w : Word) (n : Nat) :=
  release p d w+data p n

variable {p : CTS.Program} {d n s : Nat} {w : Word} {f : End.Code}
local notation "E" => sent p w n
local notation "K" => arrives p d w n
local notation "S" => seed p d w

theorem source (p : CTS.Program) (d : Nat) (w : Word) (n : Nat) :
    let e := sent p w n
    let k := arrives p d w n
    run (seed p d w) e (↑e-↑k)=false ↔ (Retry.tape p w n).head?=some true := by
  intro e k
  unfold e sent
  rw [run_add,planted,row,field,Origin.evolve,Origin.place]
  have a : (↑(Queue.stamp p w+emission p w n .head:Nat):Int)-↑k- -↑(offset p d)=
      site p w n .head := by
    have t := index_at p (offset p d) (3*n+1)
    change -(↑(Solo.date p (offset p d) n):Int)- -↑(offset p d)=(Queue.panel p).tap (3*n+1) at t
    rw [←spread] at t
    change _=(Queue.panel p).tap (3*n+1)+↑(emission p w n .head)
    unfold k arrives release
    omega
  rw [a,generated]
  cases (Retry.tape p w n).head? with
  | none => simp [Retry.name]
  | some r => cases r <;> simp [Retry.name]

theorem effect (b : Allowed d) (a : f.accept w) (live : ∀j,Retry.tape p w j≠[])
    (l : w.length≤n) (u : E<K) (h : s≤release p d w) :
    (∀i,change S E K E i≠run S E i ↔ i=↑E-↑K) ∧
    (∀t<K,change S E K t 0=run S t 0) ∧ change S E K K 0≠run S K 0 ∧
    ∀B,hear p f (fun j => change S E K (s+j) 0) B=true ↔
      s+B<K ∧ hear p f (column (run S s)) B=true := by
  obtain ⟨v,y⟩ := reaches S (Nat.le_of_lt u)
  refine ⟨single S E K,v,y,fun B => ?_⟩
  have z := exact_cut (D:=fun j => change S E K (s+j) 0) b a live h l
    (fun j m => by rw [column,←run_add];exact v _ (by unfold arrives;omega))
    (by dsimp only;rw [column,←run_add,←Nat.add_assoc,Nat.add_sub_of_le h];exact y) B
  exact z.trans (and_congr_left' (by unfold arrives;omega))

end Drift

end Rule30.DoubleRelay.Bobbin.Track.Solo
