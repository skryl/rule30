import Rule30.QueueDialBraidGuard

/-! For each depth and stage compile two finite masks once, with a
shared three-site guard. They use the known terminal words as time
references. No input selection or phase information enters the tests. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Braid
open Ruler (frame)
open Fast (Clock)
open Compass.Pulse (Word)
open Square (machine)

abbrev Mask := List (Int × Bool)

def make (c : Clock) (r t : Nat) : Mask :=
  (List.range (c.distance r+1)).map fun (j : Nat) => (c.d-↑j,frame c.x t (c.d-↑j))
def fits (m : Mask) (z : Row) := m.all fun p => z p.1==p.2
def rank (n d : Nat) := count n+(if d=2 then 4 else 3)
def reference (n : Nat) (b : Bool) (d : Nat) :=
  Reach.instant (clock n (!b) b) (tape n (!b) b) (word d) (index n d)
def arm (n : Nat) (b : Bool) (d : Nat) :=
  make (clock n (!b) b) (rank n d) (reference n b d)
def check (b : Bool) (p : Mask) (z : Row) := gate b z && fits p z
def read (n d : Nat) (z : Row) :=
  check false (arm n false d) z || check true (arm n true d) z

theorem sampled (c : Clock) (r t : Nat) (z : Row) :
    fits (make c r t) z=true ↔
      ∀i,c.tap r≤i → i≤c.d → z i=frame c.x t i := by
  simp only [fits,make,List.all_eq_true,List.mem_map,List.mem_range,beq_iff_eq]
  constructor
  · intro h i a b
    have g := h _ ⟨(c.d-i).toNat,by unfold Clock.tap at a;omega,rfl⟩
    simpa only [show c.d-↑(c.d-i).toNat=i by omega] using g
  rintro h _ ⟨j,l,rfl⟩
  exact h _ (by unfold Clock.tap;omega) (by omega)

theorem samples (c : Clock) (r t : Nat) (z : Row)
    (h : fits (make c r t) z=true) :
    Reach.view c (r+1) z=Reach.view c (r+1) (frame c.x t) := by
  funext i
  have g : c.tap r≤c.tap i.val := by
    by_cases e : i.val=r
    · rw [e];exact Int.le_refl _
    exact Int.le_of_lt (c.decreasing (by omega))
  exact (sampled c r t z).mp h _ g (by unfold Clock.tap;omega)

variable (n : Nat) (x y : Bool) (d : Nat)

theorem maskSize : (arm n y d).length=(clock n (!y) y).distance (rank n d)+1 := by simp [arm,make]

theorem threshold (l : d≤2) :
    Reach.rank (tape n x y) (word d) (index n d)=rank n d := by
  have g : d=0 ∨ d=1 ∨ d=2 := by omega
  rcases g with rfl|rfl|rfl
  · exact Reach.pair _ _ false
  · exact Reach.singleton _ _
  exact Reach.empty _ _ (by have := long n x y;unfold index;omega)

theorem polarity (q : x≠y) : (!y)=x := by
  cases x <;> cases y <;> simp at q ⊢

theorem configured (q : x≠y) (l : d≤2) :
    arm n y d=make (clock n x y) (rank n d) (tick n x y d) := by
  rw [arm,reference,polarity x y q,when _ _ _ q _ l]

theorem active (t : Nat) :
    read n d (frame (row n x y) t)=true ↔
      x≠y ∧ fits (arm n y d) (frame (row n x y) t)=true := by
  simp only [read,check,Bool.or_eq_true,Bool.and_eq_true,shielding]
  cases y <;> simp

theorem first (q : x≠y) (l : d≤2) :
    let z := row n x y
    let t := tick n x y d
    read n d (frame z t)=true ∧ ∀s<t,read n d (frame z s)=false := by
  have h := Reach.sufficient (tape n x y) (word d) (index n d) (clock n x y)
    (bound _ _ _ _) rfl
  rw [threshold _ _ _ _ l,when _ _ _ q _ l] at h
  refine ⟨(active ..).mpr ⟨q,?_⟩,?_⟩
  · rw [configured n x y d q l,sampled]
    exact fun _ _ _ => rfl
  intro s u
  apply Bool.eq_false_iff.mpr
  intro g
  have z := ((active ..).mp g).2
  rw [configured n x y d q l] at z
  exact h.2 _ u (samples _ _ _ _ z)

theorem silent (t : Nat) : read n d (frame (row n x x) t)=false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact ((active ..).mp h).1 rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Braid
