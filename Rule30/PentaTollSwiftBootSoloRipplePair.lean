import Rule30.PentaTollSwiftBootSoloRippleZero

/-! One physical rule on both words. Interpret the first as an
ordinary binary counter Y and the second as a complemented counter
X. A complete pass increments Y and performs the zero test on X.
If Y has sufficient space, the first high at the odd-packet
overflow contact is exactly the end of the halting pass. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce.Pulse.Ripple
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1900000

def span (y w : List Bool) := y.length+w.length
def pair (y w : List Bool) := code y++code w

variable {x : Row} {y w : List Bool}

theorem shift (x : Row) (m n : Nat) : lamp x (m+n)=lamp (state x m) n := by
  rw [lamp,lamp,(compose x [] m n).1]

theorem round (h : Active x) (q : x 5=true) (a : y≠[]) (b : w≠[])
    (v : Valid x (pair y w) (span y w)) :
    Active (state x (span y w)) ∧ state x (span y w) 5=true ∧
      pending x (pair y w) (span y w)=pair (add true y) (add true w) ∧
      ∀i,i<span y w → (lamp x i=true ↔
        (i+1=y.length ∧ remaining y=0) ∨ (i+1=span y w ∧ remaining w=0)) := by
  obtain ⟨s,f,g⟩ := compose x (pair y w) y.length w.length
  obtain ⟨d,e⟩ := g.mp v
  unfold pair at d e
  obtain ⟨z,r,m⟩ := block h a d
  rw [q] at m
  rw [m] at e
  obtain ⟨u,t,p⟩ := block z b e
  rw [r] at p
  unfold pair at f
  rw [m,p] at f
  unfold span pair
  rw [s]
  refine ⟨u,t,f,?_⟩
  intro i l
  by_cases k : i<y.length
  · rw [ending h a d i k,q]
    have y' : 0<w.length := by cases w <;> simp_all only [List.length_nil,List.length_cons,ne_eq,not_true_eq_false,Nat.succ_pos]
    simp only [true_and]
    exact (or_iff_left (by rintro ⟨_,_⟩;omega)).symm
  rw [show lamp x i=lamp (state x y.length) (i-y.length) by
    rw [←shift,show y.length+(i-y.length)=i by omega],ending z b e _ (by omega),r]
  simp only [true_and,show i+1≠y.length by omega,not_false_eq_true,false_and,false_or]
  exact and_congr (by omega) Iff.rfl

theorem sameWidth (reserve : remaining w<remaining y) (l : 0<remaining w) :
    span (add true y) (add true w)=span y w := by
  rw [span,span,(debit y (by omega)).1,(debit w l).1]

theorem last (h : Active x) (q : x 5=true) (a : y≠[]) (b : w≠[])
    (reserve : remaining w<remaining y)
    (v : Valid x (pair y w) (span y w*(remaining w+1))) :
    ∀i,i<span y w*(remaining w+1) →
      (lamp x i=true ↔ i+1=span y w*(remaining w+1)) := by
  generalize k : remaining w=n at v ⊢
  induction n generalizing x y w with
  | zero =>
    rw [Nat.mul_one] at v ⊢
    have f := (round h q a b v).2.2.2
    intro i l
    rw [f i l,k]
    simp [show remaining y≠0 by omega]
  | succ n ih =>
    let d := span y w
    have m : span y w*(n+1+1)=d+d*(n+1) := by unfold d;rw [Nat.mul_succ];omega
    rw [m] at v ⊢
    obtain ⟨s,t⟩ := (compose x (pair y w) d (d*(n+1))).2.2.mp v
    obtain ⟨e,z,p,c⟩ := round h q a b s
    have l : remaining (add true w)=n := by have := (debit w (by omega)).2;omega
    have f : remaining (add true w)<remaining (add true y) := by
      have := (debit y (by omega)).2;omega
    have d' : span (add true y) (add true w)=d := sameWidth reserve (by omega)
    rw [p] at t
    have vt : Valid (state x d) (pair (add true y) (add true w))
        (span (add true y) (add true w)*(n+1)) := by rw [d'];exact t
    have u := ih e z (stays _ a) (stays _ b) f l vt
    rw [d'] at u
    intro i r
    by_cases j : i<d
    · rw [c _ j]
      have p' : 0<d*(n+1) := Nat.mul_pos (by omega) (by omega)
      simp [show remaining y≠0 by omega,show remaining w≠0 by omega]
      omega
    rw [show lamp x i=lamp (state x d) (i-d) by rw [←shift,show d+(i-d)=i by omega],
      u _ (by omega)]
    omega

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce.Pulse.Ripple
