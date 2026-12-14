import Rule30.TwinRelayStream
import Rule30.DualBlock
import Rule30.DualTransition

/-!
Compile an arbitrary infinite script to the initial stock by a
recursion on finite prefixes. The stock is independent of the two
live bits. The entire unread stream is restored at each transfer.
-/
namespace Rule30.Twin.Dual
open RingScan RingScan.Carry

abbrev Program := Nat → Update
def tail (p : Program) : Program := fun k => p (k+1)
def shift (p : Program) (n : Nat) : Program := fun k => p (n+k)

def part (p : Program) : Nat → Tape
  | 0 => dark
  | m+1 => attach (compile (p 0)) (part (tail p) m)

def stream (p : Program) : Tape := fun i => part p (i+1) i

def includeTail (x : Tape) := Loop.drop (Loop.prepare (hand x)) 40

variable {x y : Tape} {p q : Program} {i n : Nat}

theorem retreat_local (a : ∀ j,j≤i → i≤j+6 → x j=y j) :
    retreat x i=retreat y i := by
  apply Loop.back_local
  intro j _ _
  apply Loop.back_local
  intro k _ _
  apply Loop.back_local
  exact fun _ _ _ => a _ (by omega) (by omega)

theorem include_local (a : ∀ j,j≤i → i≤j+12 → x j=y j) :
    includeTail x i=includeTail y i := by
  unfold includeTail Loop.drop
  apply Loop.prep_local
  intro j hj h
  by_cases b : j<40
  · simp only [hand,put,if_pos b]
  rw [hand,hand,put,put,if_neg b,if_neg b]
  apply retreat_local
  exact fun _ _ _ => a _ (by omega) (by omega)

theorem attach_tail (f : Code) (x : Tape) (i : Nat) :
    attach f x (i+70)=includeTail x i := by
  rw [attach,put,if_neg (by omega),show i+70-30=40+i by omega]
  rfl

theorem prefix_attach (f : Code) (h : ∀ j<n,x j=y j) (a : i<n+70) :
    attach f x i=attach f y i := by
  by_cases b : i<30
  · simp only [attach,put,if_pos b]
  rw [attach,attach,put,put,if_neg b,if_neg b]
  apply Loop.prep_local
  intro j hj v
  by_cases c : j<40
  · simp only [hand,put,if_pos c]
  rw [hand,hand,put,put,if_neg c,if_neg c]
  apply retreat_local
  exact fun _ _ _ => h _ (by omega)

theorem part_stable (p : Program) (n m : Nat) (e : n≤m) (i : Nat) (a : i<70*n) :
    part p m i=part p n i := by
  induction n generalizing p m i with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [part,part]
      exact prefix_attach _ (ih (tail p) m (by omega)) (by omega)

theorem generated (p : Program) (n i : Nat) (a : i<70*n) : stream p i=part p n i := by
  by_cases e : n≤i+1
  · exact part_stable p n _ e i a
  exact (part_stable p (i+1) n (by omega) i (by omega)).symm

theorem expansion (p : Program) :
    stream p=attach (compile (p 0)) (stream (tail p)) := by
  funext i
  rw [generated p (i+2) i (by omega),part]
  exact prefix_attach _ (n:=70*(i+1)) (fun j h => (generated _ _ _ h).symm) (by omega)

theorem rest (p : Program) (i : Nat) :
    stream p (i+70)=includeTail (stream (tail p)) i := by
  rw [expansion p,attach_tail]

theorem shifted (p : Program) (k : Nat) :
    stream (shift p k)=attach (compile (p k)) (stream (shift p (k+1))) := by
  have e : tail (shift p k)=shift p (k+1) := by
    funext i
    rw [tail,shift,shift,show k+(i+1)=k+1+i by omega]
  rw [expansion (shift p k),e];rfl

theorem agrees_forever (n : Nat) (w : ∀ k≥n,p k=q k) :
    ∀ i≥82*n,stream p i=stream q i := by
  induction n generalizing p q with
  | zero =>
    have e : p=q := funext (fun i => w i (by omega))
    intro _ _;rw [e]
  | succ n ih =>
    intro i a
    have h : ∀ k≥n,tail p k=tail q k := fun k l => w _ (by omega)
    rw [show i=i-70+70 by omega,rest,rest]
    exact include_local (fun _ _ _ => ih h _ (by omega))

end Rule30.Twin.Dual
