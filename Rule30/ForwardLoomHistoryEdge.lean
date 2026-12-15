import Rule30.ForwardLoomHistoryStrip

/-! A terminal interval of width determined by the input length
alone. The interval travels together with the last one. -/
namespace Rule30.SparseTag.History
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Focus.Path (seed)
open ForwardLoom.Duel (Layout)
open Prefix (End)
open Ruler (frame)

def cut (N : Nat) := (seed program).tap (Duel.address N+1)
def span (N : Nat) := (Layout.ridge program-cut N).toNat

theorem depth (N : Nat) : cut N≤-(N:Int) := by
  have h (k : Nat) : (seed program).tap k≤-(k:Int) := by
    induction k with
    | zero =>
      rw [Clock.tap,show (seed program).d=0 from rfl]
      omega
    | succ k ih =>
      have g : (seed program).tap (k+1)<(seed program).tap k := (seed program).decreasing (Nat.lt_succ_self k)
      omega
  have g := h (Duel.address N+1)
  unfold cut
  exact Int.le_trans g (by unfold Duel.address;omega)

theorem upperBound (N : Nat) : N≤span N := by
  have h := depth N
  unfold span Layout.ridge
  omega

structure Visit where
  m : Nat
  n : Nat
  b : Bool
  t : Nat
deriving DecidableEq, Repr

namespace Visit

def size (v : Visit) := Duel.size v.m v.n
def epoch (v : Visit) := (seed program).P*Sync.template v.size v.b+v.t
def edge (v : Visit) := Layout.ridge program+(↑v.t-(plan v.m v.n).offset)
def row (v : Visit) := snapshot v.m v.n v.b v.t
def ray (v : Visit) := Ruler.frame (seed program).x v.epoch

variable (v : Visit)

theorem last : End v.row v.edge := by
  rw [row,snapshot,installed]
  exact Layout.edge ..

theorem position : v.edge=Layout.ridge program+↑v.t-↑(Sync.ticks v.size)+↑(key v.size v.m) := by
  rw [edge,offset]
  have h : (plan v.m v.n).ticks=Sync.ticks v.size := rfl
  rw [h,show Duel.size v.m v.n=v.size from rfl]
  omega

theorem physical (i : Int) (h : cut v.size≤i) :
    v.row (v.edge-(Layout.ridge program-i))=v.ray i := by
  rw [row,snapshot,installed,edge,show Layout.ridge program+
    (↑v.t-(plan v.m v.n).offset)-(Layout.ridge program-i)=i+(↑v.t-(plan v.m v.n).offset) by omega]
  exact Layout.upper (plan v.m v.n) (Sync.template v.size v.b) v.t i h

theorem above (i : Int) (h : Layout.ridge program<i) : v.ray i=false := by
  have a := depth v.size
  rw [←v.physical i (by unfold Layout.ridge at h;omega)]
  exact v.last.2 _ (by omega)

end Visit
end Rule30.SparseTag.History
