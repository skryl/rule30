import Rule30.LampStopQuintWakeMeetWord

/-!
The quiet trajectory predicts the entire western boundary needed
by the terminal patch. Calculation of that patch uses no data from
the actual incoming computation.
-/
namespace Rule30.LampStop.Quint.Wake.Meet.Filter
open Grid.Revisit.ClockRail
open HiddenTile (Strip)
open Ruler (frame)
open HiddenTile.Restart (under realized)
set_option Elab.async false
set_option maxHeartbeats 22000000
set_option maxRecDepth 20000

variable {x y : Row} {b c : Bool} {i : Index} {m t r : Nat} {j : Int}
open HiddenTile.Restart (Past Bar)
variable {T : Nat}

structure AtPort (x : Row) (T : Nat) (c : Bool) : Prop where
  space : 12≤T
  phase : T%12=0
  west : ∀j : Int,j≤0 → x j=stock 0 j
  clock : ∀u,u<T → run x u 0=Beat.normal u
  now : Pair (run x T) 0 true c

theorem present (h : Ready x r m true c) : AtPort x (r+180*m) c := by
  refine ⟨by have := h.room;omega,by have := h.clock;omega,
    fun _ l => h.common l,fun _ l => h.quiet (by omega),?_⟩
  rw [run_add];exact h.atTime.arrival

def sample (T t : Nat) (j : Int) :=
  if t<T then run (stock 0) t j else run (Wake.board 0 true 0) (t-T) j

theorem westEq (h : ∀j : Int,j≤0 → x j=y j)
    (e : ∀k,k≤t → run x k 0=run y k 0) (u : j≤0) : run x t j=run y t j := by
  induction t generalizing j with
  | zero => exact h j u
  | succ t ih =>
    by_cases a : j=0
    · exact a.symm ▸ e _ (Nat.le_refl _)
    have g := fun k (l : k≤t) => e k (by omega)
    rw [run,run,step,step,ih g (j:=j-1) (by omega),ih g u,ih g (j:=j+1) (by omega)]

theorem agree (a : Pair x 0 true c) (b : Pair y 0 true c) (h : j≤0) : x j=y j := by
  by_cases z : j=0
  · rw [z]
    have f := (a.now.1 0 (by decide)).trans (b.now.1 0 (by decide)).symm
    exact f
  let k := (-j-1).toNat
  have g := (westernBit a.1 k).trans (westernBit b.1 k).symm
  rwa [show (0-1-(↑k:Int))=j by unfold k;omega] at g

theorem AtPort.observed (h : AtPort x T c) (l : t≤184) :
    run x (T+t) 0=trace c t := by rw [run_add,listen h.now l]

theorem AtPort.predicted (h : AtPort x T false) (l : t≤T+184) (u : j≤0) :
    run x t j=sample T t j := by
  rw [sample]
  split
  · rename_i e
    apply westEq h.west _ u
    intro k q
    rw [h.clock _ (by omega),silentBeat]
  rename_i e
  have s : Pair (Wake.board 0 true 0) 0 true false := (loaded 0 true 0).pair
  conv => lhs;rw [show t=T+(t-T) by omega,run_add]
  refine westEq (fun k z => agree h.now s z) ?_ u
  intro k q
  rw [listen h.now (by omega),listen s (by omega)]

def cutoff (T : Nat) := T+184
def drive (T t : Nat) :=
  let j : Int := ↑t-↑(cutoff T)
  (sample T t j).toNat+2*(sample T t (j+1)).toNat
def close (T : Nat) (x : Row) : Row := fun z =>
  if z< -↑(cutoff T) then under (drive T) 0 (cutoff T) Beat.Gate.wall z else x z

theorem front (h : ↑t-↑(cutoff T)≤j) : run (close T x) t j=run x t j := by
  apply light_cone
  intro i l _
  exact if_neg (by omega)

theorem AtPort.pair (h : AtPort x T false) (l : t<cutoff T) :
    Strip (frame (close T x) t) (-↑(cutoff T)) 2 (drive T t) := by
  intro k e
  rw [frame,front (by omega),h.predicted (by unfold cutoff at l;omega) (by omega),drive]
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
  · rw [show -↑(cutoff T)+↑(0:Nat)+(↑t:Int)=↑t-↑(cutoff T) by omega]
    exact (by decide : ∀a b : Bool,a=(a.toNat+2*b.toNat).testBit 0) _ _
  rw [show -↑(cutoff T)+↑(1:Nat)+(↑t:Int)=↑t-↑(cutoff T)+1 by omega]
  exact (by decide : ∀a b : Bool,b=(a.toNat+2*b.toNat).testBit 1) _ _

theorem AtPort.ends (h : AtPort x T false) : Past (run (close T x) (cutoff T)) 1 := by
  intro j l
  by_cases a : j=0
  · rw [a,front (by omega),cutoff,h.observed (by decide)];decide
  have z := realized (t:=0) (j:=0) (d:=cutoff T) (x:=close T x) (c:=drive T) (y:=Beat.Gate.wall)
    (fun i l => if_pos (by omega)) (fun k l=>by
      rw [Nat.zero_add,Int.natCast_zero,Int.sub_zero,Int.zero_sub]
      exact h.pair l) j (by omega)
  rwa [Nat.zero_add] at z

theorem AtPort.fixed (h : AtPort x T false) (l : cutoff T≤t) :
    run (close T x) t 0=true := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le l
  have b : Bar (run (close T x) (cutoff T)) 0 (-↑u) 0 := fun j _ a=>h.ends j (by omega)
  rw [run_add]
  simpa only [Nat.zero_add] using b.move (by decide) u 0 (by omega) (by omega)

end Rule30.LampStop.Quint.Wake.Meet.Filter
