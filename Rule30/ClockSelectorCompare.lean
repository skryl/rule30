import Rule30.ClockSelectorLine
import Rule30.ClockSelectorProgram

/-!
At a common date, compare a computed count with a lower bound.
Equality starts the next program on 1, excess starts it on 0.
In both cases the actual later countdown pulse may keep evolving.
-/
namespace Rule30.ClockSelector
open Ruler (frame)
open ForwardLoom
open ForwardLoom.Weave (Block Script width offset phase duration score)

def testBit (p N : Nat) := decide ((p+N)%68 ≥ 34)

theorem timed {x : Row} {r : Int} {p N T : Nat} {c b : Bool}
    (h : Loaded x r p (testBit p N) c) (z : Contact x r p T true b)
    (gap : T=N ∨ N+7≤T) (even : (p+N)%2=0) :
    Choice x (r-392) p (N+306) (decide (T=N)) := by
  refine ⟨fun t lt => (control h z).1 _ (by omega), ?_⟩
  rcases gap with e|e
  · subst N
    have eq : testBit p T = b := by
      rw [testBit,z.2.2]
      cases b <;> decide
    simp only [decide_true,Alert,if_true]
    exact fired h z (by rw [eq]; cases b <;> decide)
  rw [show decide (T=N) = false by simp [show T≠N by omega]]
  change ∀ i<7, Quiet _ _ _
  intro i hi
  rw [← Ruler.add]
  have a := (control h z).1 (N+306+i) (by omega)
  rw [odd,show (p+(N+306+i))%2=i%2 by omega] at a
  exact a

-- The final turn makes the pulse high. The other blocks only
-- adjust the phase of the far western periodic background.
def padding (i : Nat) : List Block :=
  List.replicate (i%3) .erase ++
  List.replicate ((4-(i+2*(i%3))/3%4)%4) .weigh ++ [.turn]

def index (w : Script) (k : Nat) : Fin 12 :=
  ⟨(2677 + Weave.base w + 34*k + 313)%12,by omega⟩

theorem pad_table : ∀ i : Fin 12, Weave.state (padding i.val) false = true ∧
    (i.val + Weave.time (padding i.val) false)%12=980%12 := by decide +kernel

def blocks (w : Script) (k : Nat) := Weave.closed w ++ padding (index w k).val
def start (w : Script) (k : Nat) := 17 + offset (blocks w k)
def atScore (w : Script) (k n : Nat) :=
  1697 + Weave.base w + Weave.time (padding (index w k).val) false + 34*n
def date (w : Script) (k : Nat) := atScore w k k

theorem reset (w : Script) (k : Nat) : (date w k + 313)%12=0 := by
  have h := (pad_table (index w k)).2
  unfold date atScore
  dsimp only [index] at h ⊢
  omega

theorem end_time (w : Script) (k : Nat) (v : Bool) :
    Weave.state (blocks w k) v = true ∧ duration (blocks w k) v = atScore w k (score w v) := by
  have f := Weave.normalized w v
  rw [blocks,Weave.state_add,duration,Weave.time_add,f.1]
  unfold duration at f
  exact ⟨(pad_table (index w k)).1,by unfold atScore; omega⟩

theorem aligned (w : Script) (k : Nat) (v : Bool) :
    (start w k + atScore w k (score w v))%34=28 := by
  have f := Weave.alignment (blocks w k) v
  rw [(end_time w k v).1,(end_time w k v).2] at f
  exact f

theorem stage_even (w : Script) (k : Nat) : (start w k + date w k)%2=0 := by
  have e := aligned w k false
  rw [← Nat.mod_mod_of_dvd (start w k + date w k) (show 2 ∣ 34 by decide),
    show (start w k + date w k)%34 = (start w k + atScore w k (score w false))%34 by
      unfold date atScore; omega, e]

def source (x : Row) (r : Int) (w : Script) (k : Nat) :=
  lay (Weave.place x (r+↑(width (blocks w k))) (blocks w k)) r (start w k)
    (testBit (start w k) (date w k)) false

variable {x : Row} {r : Int} {v : Bool} {w : Script} {k : Nat}

theorem enter (pin : x (r+↑(width (blocks w k))+957)=v) (lower : k≤score w v) :
    Choice (source x r w k) (r-392) (start w k) (date w k+306) (decide (score w v=k)) := by
  let j := r+↑(width (blocks w k))
  let p := start w k
  let t := atScore w k (score w v)
  let y := Weave.place x j (blocks w k)
  have init := Weave.loaded x j (blocks w k)
  have bit : y (j+957)=v := (Weave.upper x j (blocks w k) (by omega)).trans pin
  have on : ∀ i≥r, source x r w k i = y i := fun _ hi => if_pos hi
  have z : Contact (source x r w k) r p t true (testBit p t) := by
    have e := end_time w k v
    refine ⟨?_,?_,?_⟩
    · intro u hu i hi
      have f := init.idle bit (t:=u) (by rw [e.2]; exact hu)
      rw [show j-↑(width (blocks w k))=r by unfold j; omega] at f
      rw [Ruler.same on u (r+i) (by omega)]
      exact f _ hi
    · have f := init.arrive bit
      rw [e.1,e.2,show j-↑(width (blocks w k))=r by unfold j; omega] at f
      intro i hi
      rw [Ruler.same on t (r+i) (by omega)]
      exact f _ hi
    · have f : (p+t)%34=28 := aligned w k v
      rw [show phase true=28 by rfl,testBit]
      by_cases l : (p+t)%68 ≥ 34 <;> simp [l] <;> omega
  rw [show decide (score w v=k) = decide (t=date w k) by
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; unfold t date atScore; omega]
  exact timed (laid ..) z (by unfold t date atScore; omega) (stage_even ..)

def run (x : Row) (r : Int) (w : Script) (k : Nat) (g : Forward.Program) :=
  splice (source x r w k) (continueWith g (r-392)) (r-392) (start w k) (date w k+306)

theorem launch (pin : x (r+↑(width (blocks w k))+957)=v) (lower : k≤score w v)
    (g : Forward.Program) (i : Nat) :
    frame (run x r w k g) (date w k+313+312*i) (r-398-456*↑i) =
      Forward.eval g (decide (score w v=k)) i := by
  rw [show r-398=r-392-6 by omega]
  exact forever (enter pin lower) g i

end Rule30.ClockSelector
