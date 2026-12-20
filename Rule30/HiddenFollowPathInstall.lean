import Rule30.HiddenFollowPathSlice
import Rule30.HiddenFollowPairBridge

/-!
An explicit two-sided initial condition. The east is a disjoint-mask
query field and converter. Record k on the west is determined solely
by its data, its number and the common number of columns. No query
bit, match, product or payload answer is passed to another record.
-/
namespace Rule30.HiddenFollow.Phase.Path
open Pair (Bits Initial)
open Ruler (frame)
open Bridge (Arrival)

def index (m i : Nat) := (i-300*m)/stride m

def expand (m : Nat) (f : Bits) : Bits := fun i =>
  if slot m (index m i)=i then f (index m i) else false

def origin (m k : Nat) : Int := -↑(k*width m)
def phase (m k : Nat) := 22+13*(k*count m)

def stock {m : Nat} (b : Rows m) : Row := fun i =>
  let k := (-i-1).toNat/width m
  place (fun _ => false) (origin m k) (phase m k) (b k).body i

def machine {m : Nat} (b : Rows m) (f g : Bits) :=
  Pair.Converter.install 0 (stock b) (expand m f) (expand m g)

variable {m k : Nat} {f g : Bits} {x y : Row} {j : Int} {p : Nat} {v w : List Bool}

theorem fetch (m k : Nat) (f : Bits) : expand m f (slot m k)=f k := by
  have h : index m (slot m k)=k := by
    rw [index,slot,Nat.add_sub_cancel_left,Nat.mul_div_cancel _ (by unfold stride;omega)]
  rw [expand,h,if_pos rfl]

theorem chosen_slot (m : Nat) (h : Initial f g k) :
    Initial (expand m f) (expand m g) (slot m k) := by
  constructor
  · rw [fetch,fetch]
    exact h.1
  intro i l
  rw [expand,expand]
  split
  · rename_i e
    apply h.2
    apply Nat.lt_of_mul_lt_mul_right (a:=stride m)
    unfold slot at e l
    omega
  rfl

theorem release (b : Rows m) (h : Initial f g k) :
    Arrival (machine b f g) 0 22 State.low (744+340*slot m k) :=
  Pair.Converter.active _ _ _ _ (chosen_slot m h)

theorem idle (b : Rows m) (h : ∀i,(f i && g i)=false) (t : Nat) :
    Border (frame (machine b f g) t) 0 (22+t) := by
  apply Pair.Converter.absent
  intro i
  rw [expand,expand]
  split
  · exact h _
  rfl

theorem equal (c : Cold x j p v) (h : ∀i,j-↑(distance v)≤i → i<j → x i=y i) :
    Cold y j p v := by
  induction v generalizing j p with
  | nil => trivial
  | cons b v ih =>
    rw [distance] at h
    rw [Cold] at c ⊢
    refine ⟨fun i l => ?_,ih c.2 (fun i a z => h i (by omega) (by omega))⟩
    rw [←h _ (by omega) (by omega)]
    exact c.1 i l

theorem append (c : Cold x j p v) (d : Cold x (j-↑(distance v)) (p+13*v.length) w) :
    Cold x j p (v++w) := by
  induction v generalizing j p with
  | nil => simpa [distance] using d
  | cons b v ih =>
    rw [distance,List.length_cons,show j-↑(span b+distance v)=j-↑(span b)-↑(distance v) by omega,
      show p+13*(v.length+1)=p+13+13*v.length by omega] at d
    rw [List.cons_append]
    exact ⟨c.1,ih c.2 d⟩

theorem plate (b : Rows m) (k : Nat) :
    Cold (stock b) (origin m k) (phase m k) (b k).body := by
  apply equal (cold (fun _ => false) _ _ _)
  intro i l h
  rw [(complete (b k)).1] at l
  unfold origin at l h
  have w : (-i-1).toNat/width m=k := by
    apply Nat.div_eq_of_lt_le (by omega)
    rw [Nat.succ_mul]
    omega
  dsimp only [stock]
  rw [w]

theorem tape (b : Rows m) (f g : Bits) (k : Nat) :
    Cold (machine b f g) 0 22 (program b k) := by
  apply equal (x:=stock b)
  · induction k with
    | zero => trivial
    | succ k ih =>
      rw [program]
      apply append ih
      obtain ⟨d,z,_⟩ := balanced b k
      rw [d,z,Int.zero_sub]
      exact plate b k
  intro i _ h
  exact (Pair.Converter.west _ _ _ _ i h).symm

end Rule30.HiddenFollow.Phase.Path
