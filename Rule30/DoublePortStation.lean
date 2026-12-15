import Rule30.DoublePortLatch
import Rule30.DoubleRecall
import Rule30.DoublePortTimer

/-!
Replace the observer's retained bit by one stationary Rule 30 cell.
A blank interval gives time for all genuine zeros. An alternating
left exterior makes the cell permanently high exactly at the first
possible alias, without a table of precomputed report dates.
-/
namespace Rule30.Double.Depth.Signed.Station
open Ruler Rotor.Front.Pair.Compass
open Mask (Table)

variable (m : Table) (s : State)

/-- The stationary cell is at zero. Keep all needed rays strictly
to the right of the blank interval, with the port at baseSite. -/
def gap := 64*(horizon (anchor m s)-back m s)
def span := reach (bits m s).length (rank (anchor m s))
def baseSite := gap m s+1+span m s

def world : Row := fun i =>
  if i≤↑(gap m s) then Timer.stripe (-↑(gap m s)) i
  else install m s (i-↑(baseSite m s))

/-- Exact right-continuous transition at the stationary cell. -/
theorem signal (t : Nat) : run (world m s) t 0=decide (gap m s≤t) := by
  let d := 32*(horizon (anchor m s)-back m s)
  have e : gap m s=2*d := by unfold gap d;omega
  rw [e]
  apply Timer.signal
  intro j h
  rw [world,e,if_pos h]

theorem gate (n : Nat) : run (world m s) (64*n) 0=
    decide (horizon (anchor m s)≤back m s+n) := by
  rw [signal]
  exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq,gap];omega)

/-- Translate a present row so its right edge occupies ray 29. -/
def view (x : Row) (p : Int) : Row := fun i => x (i+(p-29))

def tip (t : Nat) : Int := ↑(baseSite m s)+29+↑t

theorem keeps (t : Nat) (i : Int) (l : -(↑(span m s):Int)≤i) :
    frame (install m s) t i=view (run (world m s) t) (tip m s t) i := by
  have e : ∀ j≥ -(↑(span m s):Int), install m s j=world m s (j+↑(baseSite m s)) := by
    intro j a
    have b : ↑(gap m s)<j+↑(baseSite m s) := by unfold baseSite;omega
    rw [world,if_neg (by omega),Int.add_sub_cancel]
  have f := Ruler.same e t i l
  rw [frame,frame,Switch.translate] at f
  rw [view,tip,show i+(↑(baseSite m s)+29+↑t-29)=i+↑t+↑(baseSite m s) by omega]
  exact f

theorem tip_at (n : Nat) : Edge (run (world m s) (64*n)) (tip m s (64*n)) := by
  have z : frame (install m s) (64*n) 29=true := by
    have h := Wide.lead m (Mask.atTime m s n)
    rw [show (29:Int)=0+↑(29:Nat) by rfl,launches,Nat.testBit_to_div_mod]
    exact decide_eq_true (by omega)
  have u := keeps m s (64*n) 29 (by omega)
  rw [view,show 29+(tip m s (64*n)-29)=tip m s (64*n) by omega] at u
  refine ⟨u.symm.trans z,?_⟩
  intro j l
  have v := keeps m s (64*n) (j-(tip m s (64*n)-29)) (by omega)
  rw [view,Int.sub_add_cancel] at v
  exact v.symm.trans (right m s n _ (by omega))

/-- The observer gets the current moving suffix at the right edge
and one bit at site zero. A failed trial just asks for more fields. -/
def sense (x : Row) (p : Int) (h : Nat) : Option Nat :=
  if x 0 then some 0 else (snapshot (view x p) h).map fun u => u.2.tag

theorem high (n : Nat) (a : run (world m s) (64*n) 0=true) :
    (Mask.atTime m s n).tag=0 := by
  rw [gate,decide_eq_true_eq] at a
  have g := over m s n a
  rw [State.tag_eq_zero]
  omega

theorem low (n : Nat) (a : run (world m s) (64*n) 0=false) :
    back m s+n<horizon (anchor m s) := by
  rw [gate,decide_eq_false_iff_not] at a
  omega

/-- At every command date of one unmodified orbit the trial gives
either the right answer immediately or no answer until the complete
self-delimiting message fits. No bit is retained between commands. -/
theorem answer (n h : Nat) (q : h≤(bits m s).length) {p : Int}
    (edge : Edge (run (world m s) (64*n)) p) :
    sense (run (world m s) (64*n)) p h =
      if run (world m s) (64*n) 0=true ∨ h=(bits m s).length
      then some (Mask.atTime m s n).tag else none := by
  rw [edge.unique (tip_at m s n),sense]
  cases a : run (world m s) (64*n) 0 with
  | true => rw [if_pos rfl,if_pos (Or.inl rfl),high m s n a]
  | false =>
    rw [if_neg (by decide)]
    by_cases e : h=(bits m s).length
    · subst h
      have f := fields_at m s (bits m s).length n
      rw [if_pos (Nat.le_refl _)] at f
      rw [← snapshot_local f (keeps m s (64*n)),snapshot_at m s _ _ (low m s n a),
        if_pos (Nat.le_refl _),if_pos (Or.inr rfl)]
      rfl
    have u := fields_at m s h n
    rw [if_neg (by omega)] at u
    have b := fields_local (h:=h) (x:=frame (install m s) (64*n))
      (y:=view (run (world m s) (64*n)) (tip m s (64*n)))
      (fun i l => keeps m s (64*n) i (by unfold span reach budget;unfold budget at l;omega))
    rw [snapshot,← b,u,if_neg (by simp [e])]
    rfl

theorem exact_report (n : Nat) :
    sense (run (world m s) (64*n)) (tip m s (64*n)) (bits m s).length =
      some (Mask.atTime m s n).tag := by
  rw [answer m s n _ (Nat.le_refl _) (tip_at m s n),if_pos (Or.inr rfl)]

end Rule30.Double.Depth.Signed.Station
