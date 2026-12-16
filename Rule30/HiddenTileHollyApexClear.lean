import Rule30.HiddenTileHollyApexClearLand
import Rule30.HiddenTileHollyApexExample

/-! Suppress the next phase-five launch by clearing x=175 at offset
541271. The same timed fault can be applied blindly to every state.
All other phase outputs and the entire continuation are unchanged. -/
namespace Rule30.TagRelay.Apex.Repeater.Clear
open HiddenTile HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Rule30.TagRelay.Sixteen.Switch (Table)
open Fir (view)

def fault (x : Row) := erase (run x 541271) 175
def serve (x : Row) (b : Bool) := if b then run (fault x) 407 else run x length

variable {x y : Row} {i : Nibble} {f : Feed} {m : Mask} {k : Nat} {r : Active}

theorem single (x : Row) (j : Int) : fault x j≠run x 541271 j ↔
    j=175 ∧ run x 541271 j=true := by
  by_cases h : j=175 <;> simp [fault,erase,h]

theorem entry (a : Table) (g : Ready x ((Bridge.compile a).tape y) i) :
    Four.Store (view (run x 541235) 170) (Lift.supply y) (Bridge.output (a i)) := by
  let s := Bridge.script a
  have z : Bridge.gap s=43639 := by
    rw [Bridge.gap,show Rule30.TagRelay.Sixteen.Switch.distance s=42240 from
      (Rule30.TagRelay.Sixteen.Switch.geometry (Bridge.target a)).2]
  have c := Cross.arrived (n:=Bridge.gap s)
    (y:=Rule30.TagRelay.Sixteen.Switch.issue s (Lift.supply y)) g (by omega)
  have b := Rule30.TagRelay.Sixteen.Switch.action (Bridge.target a) c
  have e : view (run (view (run x (3581+10*Bridge.gap s))
      (↑(Bridge.gap s)-1229)) 101264) (-42240)=view (run x 541235) 170 := by
    funext k
    rw [z,Fir.view_run,←run_add,view,view,view]
    congr 1 <;> omega
  rwa [e,Bridge.target,Bridge.before] at b

theorem high (a : Table) (g : Ready x ((Bridge.compile a).tape y) i) (h : a i=5) :
    run x 541271 175=true := by
  have b := sample (entry a g)
  rw [h,Fir.view_run,view,←run_add] at b
  exact b.trans (by decide +kernel)

theorem discard (a : Table) (g : Ready x ((Bridge.compile a).tape y) i) :
    Ready (run (fault x) 407) y (silence (a i)) := by
  have b := landed (entry a g)
  have e : erase (run (view (run x 541235) 170) 36) 5=view (fault x) 170 := by
    funext k
    rw [erase,Fir.view_run,view,view,fault,erase,←run_add]
    simp only [show (170:Int)+k=175 ↔ k=5 by omega]
  have d : view (run (view (fault x) 170) 407) (-170)=run (fault x) 407 := by
    funext k
    rw [Fir.view_run,view,view]
    congr 1;omega
  rwa [e,d,Bridge.after] at b

theorem received (a : Table) (g : Ready x ((Bridge.compile a).tape y) i) (b : Bool) :
    Ready (serve x b) y (if b then silence (a i) else a i) := by
  cases b <;> simp only [serve, Bool.false_eq_true, if_false, if_true]
  · exact Bridge.update a g
  exact discard a g

theorem selected (a : Table) (g : Ready x ((Bridge.compile a).tape y) i) :
    Ready (run x length) y (a i) ∧ Ready (serve x true) y (silence (a i)) ∧
    (silence (a i)≠a i ↔ a i=5) := by
  refine ⟨Bridge.update a g,?_,?_⟩
  · rw [serve,if_pos rfl]
    exact discard a g
  exact (by decide +kernel : ∀v : Nibble,silence v≠v ↔ v=5) _

def live (m loss : Mask) : Mask
  | 0 => m 0
  | k+1 => m (k+1) && !(loss k)

def board (x : Row) (loss : Mask) : Nat → Row
  | 0 => x
  | k+1 => serve (board x loss k) (loss k)

private theorem adjust (v : Nibble) (b q : Bool) :
    (if q then silence (phase (pending b v)) else phase (pending b v))=
      phase (pending (b && !q) v) := by decide +revert +kernel

theorem produces (f : Feed) (m loss : Mask) (r : Active) (k : Nat) :
    apply f m k (phase (here f (live m loss) r k))=phase (here f m r (k+1)) := by
  rw [apply,inverse,(displayState _ _ _ _).1,step]
  rfl

theorem restored (g : Start x f m r) (loss : Mask) (k : Nat) :
    Visit (board x loss k) f m k (here f (live m loss) r k) := by
  induction k with
  | zero => exact g
  | succ k ih =>
    have u := received _ ih.active (loss k)
    rw [produces,here,adjust] at u
    exact u

theorem genuine (g : Start x f m r) (loss : Mask)
    (a : queue f r (k+1)=[]) (h : m (k+1)=true) :
    run (board x loss k) 541271 175=true := by
  apply high _ (restored g loss k).active
  rw [produces,alarm,hit]
  exact ⟨a,h⟩

theorem clean (x : Row) (k : Nat) : board x (fun _ => false) k=run x (length*k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [board,serve,ih,Nat.mul_succ,run_add]
    rfl

end Rule30.TagRelay.Apex.Repeater.Clear
