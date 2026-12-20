import Rule30.BobbinRelayRailCountFixed

/-!
Two rows sharing the prefix before a width-w command. If at one
common depth both command exits contain actual unary counts i and j
with 7*(min i j + 1) ≥ cost w, then i=j and the two command words
are identical. This permits a fixed-width clear command since its
smaller result need not meet the lower bound.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter.Force
open RingScan Carry
set_option Elab.async false
set_option maxHeartbeats 1100000

def pad (x : Tape) : Tape
  | 0 => false
  | i+1 => x i

theorem padded (x : Tape) (i : Nat) : state (pad x) (i+1)=state x i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change (state (pad x) (i+1)).next (x i)=(state x i).next (x i)
    rw [ih]

theorem commuting (x : Tape) (k : Nat) : passes (pad x) k=pad (passes x k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [passes,passes,ih]
    funext i
    cases i with
    | zero => rfl
    | succ i => exact congrArg Carry.bit (padded (passes x k) (i+1))

variable {x y : Tape} {a w l k i j : Nat}

theorem shift (h : Band x (a+w) 0 l) : Band (pad x) (a+1+w) 0 l := by
  intro d u
  rw [commuting,show a+1+w=a+w+1 by omega,padded,h _ u]

theorem words (h : ∀ r<a,x r=y r) (hx : Holds (passes x k) (a+w) i)
    (hy : Holds (passes y k) (a+w) j) (s : cost w≤7*(i+1)) (t : cost w≤7*(j+1)) :
    ∀ r<a+w,x r=y r := by
  have g : Same (pad (passes x k)) (pad (passes y k)) (a+1) (a+1) (cost w) := by
    intro d u
    rw [commuting,commuting,padded,padded,←passes_add,←passes_add,cutoff h]
  have q := records g (shift (band hx s)) (shift (band hy t)) (by omega) (by omega) (by omega)
  intro r u
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases p : r<a
    · exact h r p
    have b : ∀ z<r,x z=y z := fun z l => ih z l (by omega)
    have d : Same x y r r k := fun z _ => cutoff b z
    have f := q (r-a) (by omega)
    rw [show a+1+(r-a)=r+1 by omega] at f
    exact (d.keep (Nat.le_refl _)).mp f

theorem ordered (h : ∀ r<a,x r=y r) (hx : Holds (passes x k) a i)
    (hy : Holds (passes y k) a j) : j≤i := by
  apply Nat.le_of_not_gt
  intro g
  have p := (hasPulse hx).2
  rw [←passes_add,cutoff h,passes_add] at p
  have q := band hy (Nat.le_refl _) (7*(i+1)) (by omega)
  rw [p,Nat.zero_add,cycle (7*(i+1)) 0 (by omega)] at q
  contradiction

theorem rigid (h : ∀ r<a,x r=y r) (hx : Holds (passes x k) (a+w) i)
    (hy : Holds (passes y k) (a+w) j) (s : cost w≤7*(min i j+1)) :
    i=j ∧ ∀ r<w,x (a+r)=y (a+r) := by
  have q := words h hx hy (by omega) (by omega)
  have v : ∀ r<a+w,y r=x r := fun _ l => (q _ l).symm
  exact ⟨Nat.le_antisymm (ordered v hy hx) (ordered q hx hy),fun _ l => q _ (by omega)⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter.Force
