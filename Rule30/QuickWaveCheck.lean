import Rule30.QuickWave

/-!
Combine finite certificates for a seven-tick background. A full
70-tick certificate that returns the strip fifteen sites to the
left can be iterated without any further hypothesis on the suffix.
-/
namespace Rule30.Quick.Seven
open Rule30.Rotor.Front

structure Move where
  plan : Plan
  dst : Strip

def verify (u : Strip) (t : Nat) (s : Strip) : List Move → Bool
  | [] => decide (s=u)
  | m::ms => decide (Check s t) && decide (Tick t s m.dst m.plan) && verify u (t+1) m.dst ms

def Span (t n : Nat) (s u : Strip) :=
  ∀ {x : Row} {j : Int}, Seen s x j t →
    Seen u (run x n) j (t+n) ∧ ∀ d<n, Read j (t+d) (run x d)

variable {s u v : Strip} {t n m : Nat}

theorem verified {ms : List Move} (e : verify u t s ms=true) : Span t ms.length s u := by
  induction ms generalizing t s with
  | nil =>
    have a : s=u := of_decide_eq_true e
    subst u
    intro x j h
    exact ⟨h,by simp⟩
  | cons p ps ih =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at e
    intro x j h
    obtain ⟨a,b⟩ := ih e.2 (h.tick e.1.2)
    rw [List.length_cons,show ps.length+1=1+ps.length by omega,run_add,
      show t+(1+ps.length)=t+1+ps.length by omega]
    refine ⟨a,?_⟩
    intro d hd
    cases d with
    | zero => exact h.check e.1.1
    | succ d =>
      rw [show d+1=1+d by omega,run_add,show t+(1+d)=t+1+d by omega]
      exact b d (by omega)

theorem Span.append (a : Span t n s u) (b : Span (t+n) m u v) : Span t (n+m) s v := by
  intro x j h
  obtain ⟨u1,u2⟩ := a h
  obtain ⟨v1,v2⟩ := b u1
  rw [run_add,←Nat.add_assoc]
  refine ⟨v1,?_⟩
  intro d hd
  by_cases lo : d<n
  · exact u2 _ lo
  rw [show d=n+(d-n) by omega,run_add,←Nat.add_assoc]
  exact v2 _ (by omega)

abbrev Joins (s u : Strip) := s.size=15+u.size ∧
  s.bits=(tile 0 ||| (u.bits <<< 15)) ∧ s.guard=u.guard

theorem Seen.restart {x : Row} {j : Int} (h : Seen u x j 70) (r : Joins s u) :
    Seen s x (j-15) 0 := by
  have eq : base 70=base 0 := by funext i;rfl
  have alg := h.aligned
  have z : Fits x (j-15) 15 (tile 0) := by
    intro i hi
    rw [h.before _ (by omega),eq,base,show ((j-15+↑i:Int)%15).toNat=i by omega]
  refine ⟨by omega,fun i hi => (h.before i (by omega)).trans (congrFun eq i),?_,?_⟩
  · rw [r.1,r.2.1]
    apply z.join _ (by decide)
    rw [show j-15+↑(15:Nat)=j by omega]
    exact h.inside
  rw [r.2.2,show j-15+↑s.size=j+↑u.size by rw [r.1];omega]
  exact h.after

theorem Span.arrival (p : Span 0 70 s u) (r : Joins s u) (k : Nat)
    {x : Row} (h : Seen s x (15*(k:Int)-15) 0) : First x (20+70*k) := by
  induction k generalizing x with
  | zero =>
    have a := (p h).2
    refine ⟨((a 20 (by decide)).1.2 (by decide) (by decide)).mpr rfl,?_⟩
    intro d hd u
    have := ((a d (by omega)).1.2 (by decide) (by omega)).mp u
    omega
  | succ k ih =>
    obtain ⟨a,b⟩ := p h
    have z := a.restart r
    rw [show (15:Int)*↑(k+1:Nat)-15-15=15*↑k-15 by omega] at z
    rw [show 20+70*(k+1)=70+(20+70*k) by omega]
    exact (ih z).extend (fun t ht => (b t ht).1.1 (by omega))

end Rule30.Quick.Seven
