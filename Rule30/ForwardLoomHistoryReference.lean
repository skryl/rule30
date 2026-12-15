import Rule30.ForwardLoomHistoryEdge

/-! Finite reference words computed from the original Queue seed
without the detector, the western arm or a cyclic tag run. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Fast.Clock

theorem reduce (c : Clock) (j u : Nat) (i : Int) (h : c.tap j≤i) :
    Ruler.frame c.x u i=Ruler.frame c.x (u%(c.P*2^(j+1))) i := by
  have g (n : Nat) : ∀ l≥c.tap j,Ruler.frame c.x ((c.P*2^(j+1))*n) l=c.x l := by
    intro l a
    have x : c.tap (j+1)<c.tap j := c.decreasing (Nat.lt_succ_self j)
    have y := c.periodic 0 (j+1) n l (by omega)
    rw [Nat.zero_add,c.zero,row,←Nat.mul_assoc] at y
    exact y
  generalize e : c.P*2^(j+1)=d at *
  have z := Ruler.same (g (u/d)) (u%d) i h
  rwa [←Ruler.add,Nat.add_comm,Nat.mod_add_div] at z

end Rule30.Rotor.Front.Pair.Compass.Queue.Fast.Clock

namespace Rule30.SparseTag.History
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Clock Top raw)
open Focus.Path (seed)
open ForwardLoom.Duel (Layout)
open Watched.Control.Motion.Vault.Ray (walk)

def sample (x : Row) (r : Int) (q : Nat) : Bits :=
  List.ofFn fun i : Fin q => x (r-↑i.val)

theorem atSample (x : Row) (r : Int) {q i : Nat} (h : i<q) :
    (sample x r q)[i]?=some (x (r-↑i)) := by
  rw [sample,List.getElem?_eq_getElem (by rw [List.length_ofFn];exact h),List.getElem_ofFn]

def base (N : Nat) := Watched.pack (List.ofFn fun i : Fin (span N+1) =>
  (seed program).x (cut N+↑i.val))

private theorem blank (i : Int) (a : Layout.ridge program<i) : (seed program).x i=false := by
  change Ruler.frame (HeadSplit.header (raw program).length (Watched.pack (raw program))) 1 i=false
  unfold Layout.ridge at a
  rw [Ruler.frame,run,run,step,HeadSplit.above _ _ _ (by omega),HeadSplit.above _ _ _ (by omega),
    HeadSplit.above _ _ _ (by omega)]
  rfl

theorem seedTop (N : Nat) : Top (seed program).x (cut N) (base N) := by
  intro i
  rw [base,Watched.pack_bit]
  by_cases l : i<span N+1
  · rw [List.getElem?_eq_getElem (by rw [List.length_ofFn];exact l),List.getElem_ofFn]
    rfl
  rw [List.getElem?_eq_none (by rw [List.length_ofFn];omega)]
  exact blank _ (by unfold span at l;omega)

namespace Visit
variable (v : Visit)

def duration := v.epoch%((seed program).P*2^(Duel.address v.size+2))
def reference := walk (base v.size) v.duration

theorem predicted (i : Nat) (l : i≤span v.size) :
    v.reference.testBit (span v.size-i)=v.ray (Layout.ridge program-↑i) := by
  have g := depth v.size
  have a : cut v.size≤Layout.ridge program-↑i := by
    unfold span Layout.ridge at *
    omega
  rw [ray,Clock.reduce _ _ _ _ a,reference,←(seedTop v.size).run v.duration (span v.size-i)]
  rw [show cut v.size+↑(span v.size-i)=Layout.ridge program-↑i by
    unfold span Layout.ridge at *
    omega]
  rfl

end Visit
end Rule30.SparseTag.History
