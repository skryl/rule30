import Rule30.TransitWestJudge
import Rule30.TransitSenseSpan

/-!
An anti-periodic source of half-period 2^n has 2^(n+1) distinct
boundary histories, already in the first 2^n observations. Any two
phases can be read persistently at their common return, while the
entire live source continues to the right unaltered.
-/
namespace Rule30.Transit.West
open Ruler (frame)
open Carrier (ray)
open Sense (Level)

private theorem copies {f : Nat → Bool} {q : Nat} (per : ∀ t, f (t+q)=f t)
    (s k : Nat) : f (s+q*k)=f s := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,per,ih]

private theorem even {f : Nat → Bool} {p q : Nat}
    (anti : ∀ t, f (t+p)= !f t) (per : ∀ t, f (t+q)=f t) : q%2=0 := by
  by_cases e : q%2=0
  · exact e
  have twice (s : Nat) : f (s+(p+p))=f s := by rw [← Nat.add_assoc,anti,anti,Bool.not_not]
  have eq : 0+q*p=p+(p+p)*(q/2) := by
    have b := congrArg (fun j => j*p) (show q=q/2+q/2+1 by omega)
    simp only [Nat.add_mul,Nat.one_mul] at b
    rw [Nat.add_mul,Nat.mul_comm p (q/2)]
    omega
  have bad := copies per 0 p
  rw [eq,copies twice,show p=0+p by omega,anti] at bad
  simp at bad

private theorem exact_period {n k : Nat} {f : Nat → Bool}
    (anti : ∀ t, f (t+2^n)= !f t) (per : ∀ t, f (t+k)=f t) (lt : k<2^(n+1)) :
    k=0 := by
  have e := even anti per
  induction n generalizing f k with
  | zero => simp at lt;omega
  | succ n ih =>
    let g (t : Nat) := f (t*2)
    have a (t : Nat) : g (t+2^n)= !g t := by
      rw [show g (t+2^n)=f (t*2+2^(n+1)) by simp [g,Nat.add_mul,Nat.pow_succ],anti]
    have r (t : Nat) : g (t+k/2)=g t := by
      unfold g
      rw [Nat.add_mul,show k/2*2=k by omega,per]
    rw [Nat.pow_succ] at lt
    have := ih a r (by omega) (even a r)
    omega

private theorem ordered {f : Nat → Bool} {n i j : Nat}
    (anti : ∀ t, f (t+2^n)= !f t) (lt : i<j) (hi : j<2^(n+1)) :
    ∃ t, t<2^n ∧ f (i+t)≠f (j+t) := by
  by_cases e : ∃ t, t<2^n ∧ f (i+t)≠f (j+t)
  · exact e
  have all (t : Nat) : f (i+t)=f (j+t) := by
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases small : t<2^n
      · exact Decidable.byContradiction (fun ne => e ⟨t,small,ne⟩)
      have hp := Nat.two_pow_pos n
      have prev := ih (t-2^n) (by omega)
      rw [show t=t-2^n+2^n by omega,← Nat.add_assoc,← Nat.add_assoc,anti,anti,prev]
  let g (t : Nat) := f (i+t)
  have a (t : Nat) : g (t+2^n)= !g t := by unfold g;rw [← Nat.add_assoc,anti]
  have r (t : Nat) : g (t+(j-i))=g t := by
    unfold g
    rw [show i+(t+(j-i))=j+t by omega,all]
  have := exact_period a r (by omega)
  omega

variable {x : Row} {d : Int} {n i j : Nat}

/-- Uniqueness needs only the first cell. The OR can expose an
even earlier difference. -/
theorem distinct (h : Level x d n) (lo : i<2^(n+1)) (hi : j<2^(n+1)) (ne : i≠j) :
    ∃ t, t<2^n ∧ trace (frame x i) d t ≠ trace (frame x j) d t := by
  have a (t : Nat) : (fun k => frame x k d) (t+2^n)= !(frame x t d) := h.flip t
  have e : ∃ t, t<2^n ∧ frame x (i+t) d≠frame x (j+t) d := by
    rcases Nat.lt_or_gt_of_ne ne with p|p
    · exact ordered (f:=fun k => frame x k d) a p hi
    obtain ⟨t,lt,q⟩ := ordered (f:=fun k => frame x k d) a p lo
    exact ⟨t,lt,Ne.symm q⟩
  obtain ⟨t,lt,q⟩ := e
  refine ⟨t,lt,fun bad => q ?_⟩
  rw [Ruler.add,Ruler.add]
  exact congrArg Prod.fst bad

theorem phases (h : Level x d n) (lo : i<2^(n+1)) (hi : j<2^(n+1)) (ne : i≠j) :
    let u := frame x i
    let v := frame x j
    let T := 2^(n+1)
    Test u v d T ∧ index u v d T<2^n := by
  obtain ⟨t,lt,e⟩ := distinct h lo hi ne
  have p := correct_pair (T:=2^(n+1)) ⟨t,by rw [Nat.pow_succ];omega,e⟩
  refine ⟨p,?_⟩
  have small : index (frame x i) (frame x j) d (2^(n+1)) ≤ t :=
    Nat.le_of_not_gt (fun q => e (p.first.prior t q))
  omega

theorem repeats (h : Level x d n) (i k : Nat) (u : Int) (l : d≤u) :
    frame (frame x i) (2^(n+1)*k) u=frame x i u := by
  rw [← Ruler.add]
  exact copies (f:=fun t => frame x t u) (fun s => h.returns s u l) i k

/-- The verdict and the original source are simultaneously present at
the first full return and at a common infinite sequence of later returns. -/
theorem simultaneous (h : Level x d n) (lo : i<2^(n+1)) (hi : j<2^(n+1)) (ne : i≠j)
    (k : Nat) :
    let u := frame x i
    let v := frame x j
    let T := 2^(n+1)
    let t := T+4*(T*k)
    let sense := judge u v d T
    let a := start u v d T
    ray (sense u) t 1=false ∧ ray (sense v) t 1=true ∧
    Supplies (frame (sense u) t) a u d ∧ Supplies (frame (sense v) t) a v d := by
  have p := (phases h lo hi ne).1
  refine ⟨p.zero.hold _,p.one.hold _,?_,?_⟩
  all_goals
    intro b hb
    have e : 2^(n+1)+4*(2^(n+1)*k)=2^(n+1)*(4*k+1) := by
      rw [Nat.mul_succ,Nat.mul_left_comm 4,Nat.add_comm]
    rw [(p.layout _ x).2.2 _ b hb,e,repeats h _ _ _ (by omega)]

end Rule30.Transit.West
