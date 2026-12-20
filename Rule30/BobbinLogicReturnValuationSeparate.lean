import Rule30.BobbinLogicReturnValuationDriver
import Rule30.Cascade

/-! The two promises have no ultimately periodic separator. This
holds both as a function of the exponent and as a function of the
actual number of repeated blocks. No behavior on inputs outside the
promise is assumed. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Valuation
open HiddenTile.Ivy.Fifo (line)
open Tail
set_option Elab.async false

def Separates (f : Nat → Prop) := ∀t z b, f (size t z b) ↔ b=true
def Through (f : Nat → Prop) (n : Nat) :=
  ∀t z b, size t z b≤n → (f (size t z b) ↔ b=true)
def Period (f : Nat → Prop) (m p : Nat) := ∀x, m≤x → (f x ↔ f (x+p))
def Periodic (f : Nat → Prop) := ∃m p, 0<p ∧ Period f m p

theorem Period.many {f : Nat → Prop} {m p : Nat} (h : Period f m p)
    (x : Nat) (a : m≤x) (n : Nat) : f x ↔ f (x+p*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact ih.trans (h _ (by omega))

theorem Period.same {f : Nat → Prop} {m p : Nat} (h : Period f m p)
    (x y : Nat) (a : m≤x) (b : m≤y) (e : x%p=y%p) : f x ↔ f y := by
  have g : x+p*(y/p)=y+p*(x/p) := by
    have := Nat.div_add_mod x p
    have := Nat.div_add_mod y p
    omega
  exact (h.many x a (y/p)).trans (g ▸ (h.many y b (x/p)).symm)

/-- If five divides the period, sample every fifth argument, keeping
the same promise. Once five no longer divides it, some multiple of
the period moves from low digit 1 to low digit 3. -/
theorem limit (p : Nat) (a : 0<p) (m : Nat)
    (f : Nat → Prop) (r : Through f (5*(m+p))) : ¬Period f (m+1) p := by
  induction p using Nat.strongRecOn generalizing m f with
  | ind p ih =>
    intro h
    by_cases e : p%5=0
    · have u : Through (fun x => f (5*x)) (5*(m/5+p/5)) := by
        intro t z b l
        dsimp only
        have q : 5*size t z b=size (t+1) z b := by
          unfold size; rw [Nat.pow_succ]; ac_rfl
        rw [q]
        exact r _ _ _ (by omega)
      apply ih (p/5) (by omega) (by omega) (m/5) _ u
      intro x hx
      dsimp only
      rw [show 5*(x+p/5)=5*x+p by omega]
      exact h _ (by omega)
    have u : ∃n, (1+p*n)%5=3 ∧ p*n≤4*p := by
      have : p%5=1 ∨ p%5=2 ∨ p%5=3 ∨ p%5=4 := by omega
      rcases this with z|z|z|z
      · exact ⟨2,by omega⟩
      · exact ⟨1,by omega⟩
      · exact ⟨4,by omega⟩
      · exact ⟨3,by omega⟩
    obtain ⟨n,z,l⟩ := u
    have yes : f (5*m+1) := by
      have j : size 0 m true=5*m+1 := by simp [size,pick]
      exact j ▸ (r 0 m true (by omega)).mpr rfl
    have bad := (h.many _ (by omega : m+1≤5*m+1) n).mp yes
    have g : 5*m+1+p*n=size 0 (m+(1+p*n)/5) false := by
      change _=1*(5*(m+(1+p*n)/5)+3)
      omega
    rw [g] at bad
    exact Bool.false_ne_true ((r _ _ false (by omega)).mp bad)

theorem incompatible (p : Nat) (a : 0<p) (m : Nat)
    (f : Nat → Prop) (r : Separates f) : ¬Period f m p :=
  fun h => limit p a m f (fun t z b _ => r t z b) (fun x hx => h x (by omega))

theorem separates_not_periodic {f : Nat → Prop} (h : Separates f) : ¬Periodic f := by
  rintro ⟨m,p,a,r⟩
  exact incompatible p a m f h r

private theorem large (k : Nat) : k<count k := by
  unfold count
  have : k<5^k := by
    induction k with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ]; omega
  omega

/-- A period of the raw population would induce an eventual period
of its values on the exponentially sparse inputs as well. -/
theorem transfer {f : Nat → Prop} (h : Periodic f) : Periodic (fun k => f (count k)) := by
  obtain ⟨m,p,a,r⟩ := h
  obtain ⟨i,j,b,_,e⟩ := Rule30.Cascade.duplicate p (fun k => 5^k%p)
    (fun _ => Nat.mod_lt _ a)
  refine ⟨m+i,j-i,by omega,?_⟩
  intro x hx
  apply r.same
  · have := large x; omega
  · have := large (x+(j-i)); omega
  change 5^i%p=5^j%p at e
  unfold count
  rw [Nat.add_mod,Nat.add_mod (5^(_+_)),
    show x+(j-i)=j+(x-i) by omega,show x=i+(x-i) from (Nat.add_sub_of_le (by omega)).symm]
  simp only [Nat.add_sub_cancel_left,Nat.pow_add]
  rw [Nat.mul_mod,Nat.mul_mod (5^j),e]

theorem raw {f : Nat → Prop} (r : Separates fun k => f (count k)) : ¬Periodic f :=
  fun h => separates_not_periodic r (transfer h)

def accepts (n : Nat) := ∃d,Run d .scale n true

private theorem extend {d n : Nat} {s : Phase} {b : Bool} (h : Run d s n b) (e : Nat) :
    Run (e+d) s n b := by
  induction h with
  | stop h => exact .stop h
  | step h _ ih => exact .step h ih

theorem abstractCases : Separates (fun k => accepts (count k)) := by
  intro t z b
  constructor
  · rintro ⟨d,h⟩
    have u := Trio.Branch.halts (extend h (size t z b+t+2))
    exact (bounded t z b (Nat.le_add_right _ d)).mp (u.mpr rfl)
  · intro a
    subst b
    exact ⟨_,executes _ _ _ (Nat.le_refl _)⟩

theorem abstractPower : ¬Periodic accepts := raw abstractCases

/-- Conditional on the two controllers. This conclusion concerns the
actual binary source's eventual exhaustion, as a function of the
number of repeated population units. -/
theorem sourcePower {c : Phase → Tape} (r : Recurs c) :
    ¬Periodic (fun n => ∃u,line Bobbin.source (Trio.tape (c .scale) n) u=[]) :=
  raw (uniform r)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Valuation
