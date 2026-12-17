import Rule30.PentaTollSwiftWakeRingDrive

/-!
Keep one fixed phase of the recurring XOR. Every possible finite
assignment from the controlling level upward occurs on that same
arithmetic progression, arbitrarily late in the one actual orbit.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Ring
open ZeroReturn Carrier
set_option Elab.async false
set_option maxHeartbeats 1700000

variable {x : Row} {c : State}

theorem stagger (t i m d : Nat) :
    t+gap i*(m+2^d)=t+gap i*m+5*2^(i+d) := by
  rw [gap,Nat.mul_add,Nat.pow_add,←Nat.mul_assoc,←Nat.add_assoc]

theorem Bank.block (b : Bank x c) (i t d : Nat)
    (l : ∀ k,k<d → (b.cell (i+k)).tick≤t) (f : Nat → Bool) :
    ∃ m,m<2^d ∧ ∀ k,k<d → b.read (i+k) (t+gap i*m)=f k := by
  induction d with
  | zero => exact ⟨0,by decide,fun k h => by omega⟩
  | succ d ih =>
    obtain ⟨m,u,g⟩ := ih (fun k h => l k (by omega))
    by_cases a : b.read (i+d) (t+gap i*m)=f d
    · refine ⟨m,by rw [Nat.pow_succ];omega,fun k h => ?_⟩
      by_cases e : k=d
      · rw [e];exact a
      exact g k (by omega)
    refine ⟨m+2^d,by rw [Nat.pow_succ];omega,fun k h => ?_⟩
    rw [stagger]
    have z := l k h
    by_cases e : k=d
    · subst k
      rw [b.flip _ _ (by omega)]
      exact (show ∀ a b : Bool,a≠b → (!a)=b by decide) _ _ a
    exact (b.intact _ _ _ (by omega) (by omega)).trans (g k (by omega))

theorem Bank.suffix (b : Bank x c) (i t d lo : Nat) (f : Nat → Bool) :
    ∃ m,lo≤t+gap i*m ∧ ∀ k,k<d → b.read (i+k) (t+gap i*m)=f k := by
  let n := lo+(b.cell (i+d)).tick
  have a : n≤gap i*n := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (Nat.two_pow_pos _))
  have l (k : Nat) (v : k<d) : (b.cell (i+k)).tick≤t+gap i*n := by
    have z := (b.ordered (show i+k<i+d by omega)).2.2
    unfold n at a ⊢
    omega
  obtain ⟨m,_,h⟩ := b.block i _ d l f
  refine ⟨n+m,?_,?_⟩ <;> rw [Nat.mul_add,←Nat.add_assoc]
  · unfold n at a ⊢;omega
  exact h

def Raw (b : Bank x c) (i u n : Nat) (f : Nat → Bool) (p : Bool) :=
  (∀ k,k<n+2 → b.read (i+k) u=f k) ∧
  b.drive (i+1) u=(p ^^ f 0) ∧
  ray x u ((b.cell (i+1)).site-1)=false ∧
  b.read (i+1) (u+1)=((p ^^ f 0) ^^ f 1)

theorem Link.carry {b : Bank x c} {i t : Nat} (g : Link b i t) (n lo : Nat)
    (f : Nat → Bool) :
    ∃ m,lo≤t+gap i*m ∧ Raw b i (t+gap i*m) n f (b.drive (i+1) t ^^ b.read i t) := by
  obtain ⟨m,l,a⟩ := b.suffix i t (n+2) lo f
  have v := (g.forever m).1
  have z := g.polarity m
  dsimp only at z
  have r : b.read i (t+gap i*m)=f 0 := a 0 (by omega)
  rw [r] at z
  refine ⟨m,l,a,z,(b.exact _).1.1 _ v,?_⟩
  rw [b.update _ _ v,z,a 1 (by omega)]

theorem Bank.carry (b : Bank x c) (i : Nat) :
    ∃ t p,Link b i t ∧ ∀ n lo (f : Nat → Bool),
      ∃ m,lo≤t+gap i*m ∧ Raw b i (t+gap i*m) n f p := by
  obtain ⟨t,_,_,g⟩ := b.link i (b.cell (i+1)).tick (Nat.le_refl _)
  exact ⟨t,_,g,g.carry⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Ring
