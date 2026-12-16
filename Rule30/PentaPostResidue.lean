import Rule30.PentaPostBuffer
import Rule30.PentaPostPath

/-! Even a finite-state adaptive choice among bounded offsets
from the first common exposure cannot solve the general problem.
Allow arbitrary dependence on the laboratory date. -/
namespace Rule30.Penta.Post
set_option Elab.async false
variable {m : Nat}

theorem bounded_choice (cut k : Nat) (b : Meter m)
    (T : Nat → Nat → Nat) (mask : Nat → Nat → Bool) (small : ∀ d s,T d s≤k) :
    ¬∀x,Clear x → Bounded x → ∀d≥cut,
      mask d (b.code x d)=polarity (trace x) d (T d (b.code x d)) := by
  classical
  intro h
  let L := 2^(2*k)
  let code (x : Row) (d : Nat) :=
    b.code x (max cut d)*L+Buffer.cells x (max cut d) k
  let N := m*L
  have limit (x : Row) (d : Nat) : code x d<N := by
    have t := Nat.mul_le_mul_right L (b.bound x (max cut d))
    have a : Buffer.cells x (max cut d) k < L := Buffer.bound _ _ _
    rw [Nat.succ_mul] at t
    unfold code N
    omega
  have split (x y : Row) (d : Nat) (l : cut≤d) (e : code x d=code y d) :
      b.code x d=b.code y d ∧ Buffer.cells x d k=Buffer.cells y d k := by
    simp only [code,Nat.max_eq_right l] at e
    exact joint_eq (Buffer.bound _ _ _) (Buffer.bound _ _ _) e
  have aligned (x y : Row) (d : Nat) (a : Clear x) (f : Bounded x)
      (c : Clear y) (g : Bounded y) (l : cut≤d) (e : code x d=code y d) :
      polarity (trace x) d 0=polarity (trace y) d 0 := by
    obtain ⟨z,w⟩ := split x y d l e
    have r := h x a f d l
    rw [z,h y c g d l] at r
    exact Buffer.back a c w (small _ _) r.symm
  have advance : ∀ ⦃x y d⦄, Clear x → Bounded x → Clear y → Bounded y →
      code x d=code y d → trace x d=trace y d → code x (d+1)=code y (d+1) := by
    intro x y d a f c g e u
    by_cases l : cut≤d
    · obtain ⟨z,w⟩ := split x y d l e
      have same : x (-↑d)=y (-↑d) := by
        rw [←word_at a,←word_at c,word,word,read,read,aligned x y d a f c g l e,u]
      simp only [code,Nat.max_eq_right (show cut≤d+1 by omega),
        b.step a f c g z u,Buffer.next w same]
    simpa only [code,Nat.max_eq_left (show d+1≤cut by omega),
      Nat.max_eq_left (show d≤cut by omega)] using e
  let meter : Meter N := ⟨code,limit,advance⟩
  let display (d s : Nat) := decide (∃ x,Clear x ∧ Bounded x ∧
    code x d=s ∧ polarity (trace x) d 0=true)
  apply past_clock (k:=1) (by decide) cut meter (fun _ => 0) (fun _ _ => rfl) display
  intro x a f d l
  rw [Bool.eq_iff_iff]
  simp only [display,decide_eq_true_eq]
  constructor
  · rintro ⟨y,c,g,e,r⟩
    exact (aligned x y d a f c g l e.symm).trans r
  exact fun r => ⟨x,a,f,rfl,r⟩

theorem bounded_log (cut k : Nat) (b : Meter m)
    (T : Nat → Nat → Nat) (mask : Nat → Nat → Bool) (small : ∀ d s,T d s≤k) :
    ¬∀x,Clear x → Bounded x → ∀d≥cut, (trace x d ^^ mask d (b.code x d))=
      Path.trace x (Path.begin d+T d (b.code x d)) := by
  intro h
  apply bounded_choice (cut+k+2) k b T mask small
  intro x a f d l
  have r : d<d*d := room (by omega)
  have y : d<Path.begin d :=
    Nat.lt_trans r Nat.lt_two_pow_self
  have z := Path.double d
  have w := small d (b.code x d)
  have g := h x a f d (by omega)
  rw [Path.trace,Path.site,Path.focus (d:=d) (by omega) (by omega),
    ←exact a,full (by omega) a,read,Bool.xor_right_inj] at g
  exact g

end Rule30.Penta.Post
