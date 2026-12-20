import Rule30.TrackSpoolSpindleWatchFourRailSync

/-!
Compile finite instructions against the actual infinite carrier.
Agreement of finite prefixes is enough to use each of the existing
finite-strip proofs, including on the full western half-line.
-/
namespace Rule30.TrackSpool.Spindle.Watch.Four.Rail
open StripPlan (Part)
open Plan.Packed (pack pack_bit pack_lt)
set_option maxRecDepth 5800
set_option maxHeartbeats 5000000

def stream (i : Nat) := base 0 (-1-↑i)
def last (n : Nat) : Part :=
  ⟨n,n,pack (fun i => stream (n-1-i)) n,by omega,pack_lt _ _⟩
def prepare : List Part → Nat → Bool
  | [] => stream
  | p::ps => StripPlan.before p (prepare ps)
def Loaded (x : Row) (j : Int) (ps : List Part) :=
  ∀n, StripPlan.Ready x j (ps++[last n])

theorem sameState {f g : Nat → Bool} (p : Part) (k : Nat)
    (h : ∀i,i<k → f i=g i) :
    StripPlan.state p f k=StripPlan.state p g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [StripPlan.state,StripPlan.state,ih (fun i l => h i (by omega)),h _ (by omega)]

theorem cell (n i : Nat) (l : i<n) : StripPlan.bits [last n] i=stream i := by
  rw [StripPlan.bits,StripPlan.before,if_pos (show i<(last n).width from l)]
  change (pack (fun j => stream (n-1-j)) n).testBit (n-1-i)=_
  rw [pack_bit,decide_eq_true (by omega),Bool.true_and,show n-1-(n-1-i)=i by omega]

theorem readyAt (ps : List Part) (n i : Nat) (l : i<StripPlan.width (ps++[last n])) :
    prepare ps i=StripPlan.bits (ps++[last n]) i := by
  induction ps generalizing i with
  | nil =>
    rw [List.nil_append]
    exact (cell n i l).symm
  | cons p ps ih =>
    rw [List.cons_append,StripPlan.width] at l
    rw [List.cons_append,prepare,StripPlan.bits,StripPlan.before,StripPlan.before]
    split
    · rfl
    rw [ih _ (by omega),sameState p (i-p.width) (fun k h => ih k (by omega))]

variable {x : Row} {j : Int} {q : State}

theorem installed {ps : List Part} (h : ∀i : Nat,x (j-1-↑i)=prepare ps i) :
    Loaded x j ps := by
  intro n i l
  rw [h,readyAt ps n i l]

theorem dock (h : Port x j q) (s : Loaded x j []) : Active x j q := by
  refine ⟨h,?_⟩
  intro i l
  let k := (j-1-i).toNat
  have a := s (k+1) k (show k<k+1 by omega)
  rw [List.nil_append,cell _ _ (by omega),show j-1-↑k=i by unfold k;omega] at a
  rw [a,stream,base,base,show -1-↑k-0=i-j by unfold k;omega]

end Rule30.TrackSpool.Spindle.Watch.Four.Rail
