import Rule30.BobbinRelayRailFive

/-!
Uniform infinite instruction stock for the five-state register.
A finite change to the instruction tape changes only a finite patch
of the initial row. Ultimately periodic programs have periodic exteriors.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail
open RingScan Shadow.Control
set_option Elab.async false

abbrev Program := Nat → Bool
def packed (b : Bool) (s : Tape) := Rec.concat (mask b) 36 (load boundary s)

def unroll (f : Program) (j : Nat) : Nat → Tape
  | 0 => dark
  | k+1 => packed (f j) (unroll f (j+1) k)

def stock (f : Program) (j : Nat) : Tape := fun i => unroll f j (i+1) i

theorem stable (f : Program) (j k m i : Nat) (lt : i<k) (le : k≤m) :
    unroll f j k i=unroll f j m i := by
  induction k generalizing j m i with
  | zero => omega
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [unroll,unroll,packed,packed,Rec.concat,Rec.concat]
      split
      · rfl
      exact loadLocal (n:=k) (fun r hr => ih _ _ r hr (by omega)) _ _ (by omega)

theorem expose (f : Program) (j : Nat) :
    stock f j=packed (f j) (stock f (j+1)) := by
  funext i
  change unroll f j (i+1) i=_
  rw [unroll,packed,packed,Rec.concat,Rec.concat]
  split
  · rfl
  exact loadLocal (n:=i) (fun r hr =>
    (stable f (j+1) (r+1) i r (by omega) hr).symm) _ _ (by omega)

theorem equal {f g : Program} {j k : Nat} (agree : ∀ i,f (j+i)=g (k+i)) :
    stock f j=stock g k := by
  have h (d : Nat) : unroll f j d=unroll g k d := by
    induction d generalizing j k with
    | zero => rfl
    | succ d ih =>
      rw [unroll,unroll,show f j=g k from agree 0,
        ih (j:=j+1) (k:=k+1) (fun i => by rw [Nat.add_assoc,Nat.add_assoc,agree])]
  funext i
  exact congrFun (h (i+1)) i

theorem step (f : Program) (j i : Nat) (h : 6≤i) :
    stock f j (36+i)=steps (stock f (j+1)) 3 i := by
  rw [expose f j,packed,Rec.concat,if_neg (by omega),show 36+i-36=i by omega,
    loadWindow _ _ _ h]

theorem shifted {x y : Tape} {n m : Nat}
    (eq : ∀ i,m≤i → x (n+i)=y i) (t i : Nat) (hi : m+2*t≤i) :
    steps x t (n+i)=steps y t i := by
  induction t generalizing i with
  | zero => exact eq i hi
  | succ t ih =>
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤i by omega)
    rw [Nat.add_comm 2 i,←Nat.add_assoc,steps,steps,push,push,
      Nat.add_assoc n i 2,Nat.add_assoc n i 1,
      ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem travel (f : Program) (j k i : Nat) (hi : 6*k≤i) :
    stock f j (36*k+i)=steps (stock f (j+k)) (3*k) i := by
  induction k generalizing j i with
  | zero => simp [steps]
  | succ k ih =>
    rw [show 36*(k+1)+i=36+(36*k+i) by omega,step _ _ _ (by omega),
      show 3*(k+1)=3*k+3 by omega,steps_add,show j+(k+1)=j+1+k by omega]
    exact shifted (m:=6*k) (ih (j+1)) 3 _ (by omega)

theorem finitePatch {f g : Program} {k : Nat} (eq : ∀ i≥k,f i=g i)
    (i : Nat) (hi : 42*k≤i) : stock f 0 i=stock g 0 i := by
  have tails : stock f (0+k)=stock g (0+k) := equal (fun r => eq _ (by omega))
  rw [show i=36*k+(i-36*k) by omega,travel _ _ _ _ (by omega),
    travel _ _ _ _ (by omega),tails]

theorem periodic {f : Program} {j k : Nat} (pos : 0<k)
    (cycle : ∀ i, f (j+k+i)=f (j+i)) :
    ∃ b p, 0<p ∧ b+p≤2^(42*k) ∧ Repeats (stock f j) b p := by
  have e : stock f (j+k)=stock f j := equal cycle
  rw [show 42*k=36*k+2*(3*k) by omega]
  apply Rec.recurrence (by omega)
  intro i hi
  rw [travel _ _ _ _ (by omega),e]

theorem ultimate {f : Program} {j k : Nat} (pos : 0<k)
    (cycle : ∀ i, f (j+k+i)=f (j+i)) : Rec.Ultimately (stock f 0) := by
  obtain ⟨b,p,hp,_,r⟩ := periodic pos cycle
  refine ⟨42*j+b,p,hp,?_⟩
  intro i hi
  let z := i-36*j
  have hz : b+6*j≤z := by unfold z;omega
  have e := Rec.window (stock f j) (3*j) p z (by omega) (fun m _ l => r _ (by omega))
  rw [show i=36*j+z by unfold z;omega,Nat.add_assoc,
    travel _ _ _ _ (by omega),travel _ _ _ _ (by omega),Nat.zero_add]
  exact e

end Rule30.ForwardLoom.Bobbin.Relay.Rail
