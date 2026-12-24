import Rule30.CouplerStripeDuplexWindow

/-! An intrinsic pair of zeros steps east by two sites every two
ticks until the first live command reaches it. The command travels
west. No condition is imposed on the evolving field behind it. -/
namespace Rule30.WriteChain.Duplex
open Strip Halo
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def point (i n : Nat) (s : Bits) : Int := 2*↑i-1+4*↑n+startAt s
def front (s : Bits) : Row := fun j =>
  decide (j=0 ∨ j=1 ∨ j=3 ∧ value s=true)

structure Fuel (x : Row) (i n : Nat) (s : Bits) : Prop where
  west : ∀j≤(2:Int)*↑i,x j=stripe j
  body : ∀j : Int,2*↑i<j → j≤point i n s+3 → x j=front s (j-point i n s)

theorem point.bounds (i n : Nat) (s : Bits) :
    2*↑i+4*↑n+3≤point i n s ∧ point i n s≤2*↑i+4*↑n+4 := by
  unfold point startAt
  split <;> omega

theorem First.loaded {p : Code} {k : Nat} (h : First p k) {x : Row}
    (a : Near x (wire p) (origin k+14)) : Fuel (run x 6) 6 (3*k) (p k) := by
  have u := h.positive
  have eq (j : Int) (l : j<origin k) : run x 6 j=if j≤12 then stripe j else false := by
    rw [a.after 6 _ (by omega),h.ahead.after 6 _ (by omega),cleared]
  have z : point 6 (3*k) (p k)=origin k+startAt (p k) := by unfold point origin;omega
  have g := point.bounds 6 (3*k) (p k)
  constructor
  · intro j l
    rw [eq _ (by unfold origin;omega),if_pos (by omega)]
  intro j l r
  by_cases e : j<origin k
  · rw [eq _ e,if_neg (by omega),front]
    simp [value] <;> unfold origin at e <;> omega
  rw [a.after 6 _ (by unfold origin at *;omega),z]
  have w := h.window (j-origin k) (by omega) (by omega)
  rw [show origin k+(j-origin k)=j by omega] at w
  rw [w,tag,front,Bool.eq_iff_iff]
  cases value (p k) <;> simp only [decide_eq_true_eq, Bool.false_eq_true, and_false, or_false, and_true] <;> omega

private theorem advancing (s : Bits) (j : Int) (l : j≤1) :
    run (front s) 2 j=front s (j+2) := by
  by_cases a : j< -2
  · have z (i : Int) (p : i<0) : front s i=false := by simp [front];omega
    change step (step (front s)) j=_
    have y (i : Int) (p : i+1<0) : step (front s) i=false := by
      rw [step,z _ (by omega),z _ (by omega),z _ (by omega)]
      rfl
    rw [step,y _ (by omega),y _ (by omega),y _ (by omega),z _ (by omega)]
    rfl
  rcases show j= -2 ∨ j= -1 ∨ j=0 ∨ j=1 by omega with rfl|rfl|rfl|rfl <;>
    rcases s with ⟨a,b⟩ <;> cases a <;> cases b <;> rfl

variable {x : Row} {i n : Nat} {s : Bits}

theorem Fuel.zero (h : Fuel x i n s) (j : Int)
    (l : 2*↑i<j) (r : j<point i n s) : x j=false := by
  rw [h.body _ l (by omega)]
  simp [front] <;> omega

theorem Fuel.wait (h : Fuel x i (n+1) s) :
    Mark x i false false ∧ x (2*↑i+4)=false ∧ step x (2*↑i+5)=false := by
  have p := point.bounds i (n+1) s
  have z (j : Int) (l : 2*↑i<j) (r : j≤2*↑i+6) : x j=false := h.zero _ l (by omega)
  refine ⟨⟨h.west,z _ (by omega) (by omega),z _ (by omega) (by omega),
    z _ (by omega) (by omega),z _ (by omega) (by omega)⟩,z _ (by omega) (by omega),?_⟩
  rw [step,z _ (by omega) (by omega),z _ (by omega) (by omega),z _ (by omega) (by omega)]
  rfl

private theorem window (h : Fuel x i n s) (u : Int)
    (f : 2*↑i+1-point i n s≤u) (g : u≤3) :
    x (point i n s+u)=front s u := by
  rw [h.body _ (by omega) (by omega),show point i n s+u-point i n s=u by omega]

theorem Fuel.next (h : Fuel x i (n+1) s) : Fuel (run x 2) (i+1) n s := by
  have p := h.wait.1
  have z : point (i+1) n s=point i (n+1) s-2 := by unfold point;omega
  constructor
  · intro j l
    by_cases a : j<2*↑i+2
    · exact p.relay.2.2.2.1 j a
    rw [show j=2*↑i+2 by omega,p.relay.2.2.1,p.relay.1,alternating.two,high]
    rfl
  intro j l r
  let d := point i (n+1) s
  have a := shifted (window h) 2 (j-d) (by dsimp [d];omega) (by dsimp [d];omega)
  rw [show point i (n+1) s+(j-d)=j by dsimp [d];omega,
    advancing s _ (by dsimp [d];omega)] at a
  rw [a,z,show j-d+2=j-(point i (n+1) s-2) by dsimp [d];omega]

end Rule30.WriteChain.Duplex
