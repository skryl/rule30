import Rule30.TwinRelayStep

/-!
A finite-prefix construction of the infinite input. Remove one
instruction and the remaining code is related by a local transform.
Its construction uses only the supplied instructions.
-/
namespace Rule30.Twin.Loop
open RingScan

abbrev Script := Nat → Instruction

def tail (p : Script) : Script := fun i => p (i+1)
def shift (p : Script) (n : Nat) : Script := fun i => p (n+i)

def part (p : Script) : Nat → Tape
  | 0 => dark
  | n+1 => attach (p 0) (part (tail p) n)

def stream (p : Script) : Tape := fun i => part p (i+1) i

variable {x y : Tape} {i n : Nat} {p q : Script}

theorem back_local (a : Carry) (w : ∀ r,r≤i → i≤r+2 → x r=y r) :
    back a x i=back a y i := by
  match i with
  | 0 => rw [back,back,w _ (by omega) (by omega)]
  | 1 => rw [back,back,w _ (by omega) (by omega),w _ (by omega) (by omega)]
  | i+2 =>
    rw [back,back,w _ (by omega) (by omega),w _ (by omega) (by omega),w _ (by omega) (by omega)]

theorem prep_local (w : ∀ r,r≤i → i≤r+6 → x r=y r) :
    prepare x i=prepare y i := by
  apply back_local
  intro a l h
  apply back_local
  intro b u k
  apply back_local
  exact fun _ _ _ => w _ (by omega) (by omega)

theorem prefix_attach (c : Instruction) (w : ∀ r<n,x r=y r) (a : i<n+71) :
    attach c x i=attach c y i := by
  by_cases b : i<71
  · simp only [attach,if_pos b]
  rw [attach,attach,if_neg (show ¬i<42 by omega),if_neg (show ¬i<42 by omega),
    if_neg (show ¬i<67 by omega),if_neg (show ¬i<67 by omega),if_neg b,if_neg b]
  exact prep_local (fun _ _ _ => w _ (by omega))

theorem part_stable (p : Script) (n m : Nat) (e : n≤m) (i : Nat) (a : i<71*n) :
    part p m i=part p n i := by
  induction n generalizing p m i with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [part,part]
      exact prefix_attach _ (ih (tail p) m (by omega)) (by omega)

theorem generated (p : Script) (n i : Nat) (a : i<71*n) : stream p i=part p n i := by
  by_cases e : n≤i+1
  · exact part_stable p n _ e i a
  exact (part_stable p (i+1) n (by omega) i (by omega)).symm

theorem expansion (p : Script) :
    stream p=attach (p 0) (stream (tail p)) := by
  funext i
  rw [generated p (i+2) i (by omega),part]
  exact prefix_attach _ (n:=71*(i+1)) (fun j h => (generated _ _ _ h).symm) (by omega)

theorem rest (p : Script) (i : Nat) :
    stream p (i+71)=prepare (stream (tail p)) i := by
  rw [expansion p,attach,if_neg (by omega),if_neg (by omega),if_neg (by omega),
    Nat.add_sub_cancel]

theorem shifted (p : Script) (k : Nat) :
    stream (shift p k)=attach (p k) (stream (shift p (k+1))) := by
  have e : tail (shift p k)=shift p (k+1) := by
    funext i
    rw [tail,shift,shift,show k+(i+1)=k+1+i by omega]
  rw [expansion (shift p k),e];rfl

theorem agrees_forever (n : Nat) (w : ∀ k≥n,p k=q k) :
    ∀ i≥77*n,stream p i=stream q i := by
  induction n generalizing p q with
  | zero =>
    have e : p=q := funext (fun i => w i (by omega))
    intro _ _;rw [e]
  | succ n ih =>
    intro i a
    have h : ∀ k≥n,tail p k=tail q k := fun k l => w _ (by omega)
    rw [show i=i-71+71 by omega,rest,rest]
    exact prep_local (fun _ _ _ => ih h _ (by omega))

end Rule30.Twin.Loop
