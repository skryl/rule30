import Rule30.CompassProbeInputs

/-!
A delayed XOR on independent operands. The first operand is a
write on an earlier scan. Its ray will later cross a new scan,
controlling the update of a second, independently settable bit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Probe
open Ruler

structure Transfer (n d s m e v u : Nat) : Prop where
  first : Pass seed n d s
  second : Pass seed m e v
  later : 32*n+wait d+5<32*m
  separate : s+4<e
  location : s+2≤u ∧ u≤s+4
  branch : ∀ c, Pass (trial s u true c) m s u
  skip : Pass (trial s u false true) m u (target (launch (trial s u false true) m) u)
  action : ∀ b c, Selects seed n d s m u (trial s u b c)

variable {n d s m e v u : Nat}

theorem transfer (a : Lead (launch seed n) d) (b : Lead (launch seed m) e)
    (late : 32*n+wait d+5<32*m) (l : s=target (launch seed n) d)
    (sep : s+4<e) :
    Transfer n d s m e (target (launch seed m) e) (target (launch (arm s true) m) s) := by
  obtain ⟨p,f,g⟩ := enables a (arm.edge s) l b sep
  let u := target (launch (arm s true) m) s
  have r : s+2≤u ∧ u≤s+4 := p.near
  refine ⟨by rw [l];exact a.pass,b.pass,late,sep,r,fun c => (g _ (trial.above _ _ _ c)).1,?_,?_⟩
  · have q : Rightmost (launch (trial s u false true) m) (launch seed m) (loc u) :=
      front (trial.edge s u false) _
    exact (shifted q b (by omega)).pass
  intro t z
  cases t with
  | false => exact f _ (trial.above _ _ false z)
  | true => exact (g _ (trial.above _ _ true z)).2

theorem Transfer.signal (h : Transfer n d s m e v u) (b c : Bool) :
    Contact (trial s u b c) m s ↔ b=true := by
  cases b with
  | true => exact iff_of_true (h.branch c).contact rfl
  | false =>
    refine iff_of_false (fun a => ?_) (by decide)
    cases c with
    | false =>
      have r : s=e := Contact.unique a h.second.contact
      have := h.separate
      omega
    | true =>
      have r := Contact.unique a h.skip.contact
      have := h.location
      omega

theorem Transfer.output (h : Transfer n d s m e v u) (b c : Bool) :
    written (trial s u b c) m s u=(raw (trial s u b c) m u (wait s) ^^ b) := by
  have l : s<u := by have := h.location;omega
  rw [(h.action b c).2,trial.write l]
  exact (show ∀ a b c : Bool, (a ^^ ((b ^^ c) ^^ b))=(a ^^ c) by decide) _ _ _

/-- The two requested operands are literal values, one observed
at the first write, the other immediately before the second write. -/
theorem Transfer.program (h : Transfer n d s m e v u) (w old : Bool) :
    ∃ b c : Bool,
      let x := code.row (Probe.program s u b c)
      Pass x n d s ∧ written x n d s=w ∧ raw x m u (wait s)=old ∧
      (Contact x m s ↔ w≠written seed n d s) ∧
      written x m s u=(old ^^ (w ^^ written seed n d s)) := by
  let b := w ^^ written seed n d s
  let c := old ^^ raw (arm s b) m u (wait s)
  have l : s<u := by have := h.location;omega
  have a : written (trial s u b c) n d s=w := by
    rw [trial.write l]
    exact (show ∀ p q : Bool, (p ^^ (q ^^ p))=q by decide) _ _
  have t : raw (trial s u b c) m u (wait s)=old := by
    rw [trial.old]
    exact (show ∀ p q : Bool, (p ^^ (q ^^ p))=q by decide) _ _
  refine ⟨b,c,?_⟩
  dsimp only
  rw [trial.input l,h.signal,h.output,t]
  refine ⟨(h.action b c).1,a,rfl,?_,rfl⟩
  exact (show ∀ p q : Bool, (p ^^ q)=true ↔ p≠q by decide) _ _

end Rule30.Rotor.Front.Pair.Compass.Probe
