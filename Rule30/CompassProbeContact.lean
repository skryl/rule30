import Rule30.CompassProbeChain

/-!
For every input there is a first contact exactly when the launch
tape is nonempty. A silent launch can occur at most once.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Probe
open Ruler
open Arithmetic (Tape Agree iterate)
open Odometer (blank)

variable {x : Row} {n d s : Nat}

theorem noSignal (h : Ready x) (p : ∀ k≤d, mask x k=false) : window x d=label d := by
  rw [window,wait,label,show 10*(d/20)=5*(2*(d/20)) by omega]
  have z : frame x (5*(2*(d/20))) (loc d)=frame rail (5*(2*(d/20))) (loc d) := by
    apply cone
    intro j lo hi
    have q : j<0 := by unfold loc at hi;omega
    by_cases a : -13≤j
    · rw [h _ a,seed.below _ q]
    obtain ⟨k,rfl⟩ : ∃ k : Nat, j=loc k :=
      ⟨(-14-j).toNat,by unfold loc;omega⟩
    have b := p k (by unfold loc at lo;omega)
    rw [← h.whole,put.at,b,Bool.xor_false]
  rw [z,rail.period]

theorem Lead.signal (h : Lead (launch x n) d) : Contact x n d := h.pass.contact

theorem Contact.sound (a : Contact x n d) (h : Ready x) : Lead (launch x n) d := by
  let y := launch x n
  have r : Ready y := launch.ready h _
  let i := Odometer.first (mask y) d
  obtain ⟨_,lo,hi⟩ := Odometer.first_spec (mask y) d
  have g : mask y i=true := by
    by_cases b : mask y i=false
    · have q : i=d := hi b
      have p : ∀ k≤d, mask y k=false := by
        intro k hk
        by_cases l : k=i
        · rwa [l]
        exact lo k (show k<i by omega)
      have e := a.2
      rw [peek.window,show launch x n=y from rfl,noSignal r p] at e
      cases t : label d <;> simp [t] at e
    exact (show ∀ a : Bool, a≠false → a=true by decide) _ b
  have l : Lead y i := by rw [← r.whole];exact frontAt lo g
  have eq := a.unique (Lead.signal (x:=x) (n:=n) l)
  rwa [eq]

theorem detects (h : Ready x) (n : Nat) :
    (∃ d, Contact x n d) ↔ launch x n≠seed := by
  constructor
  · rintro ⟨d,p⟩ eq
    have a := p.2
    rw [peek.window,eq,noSignal (x:=seed) (fun _ _ => rfl) (by
      rw [← put.blank,mask.put]; exact fun _ _ => rfl)] at a
    cases t : label d <;> simp [t] at a
  intro ne
  have r := launch.ready h n
  have a : ∃ i, mask (launch x n) i=true := by
    apply Classical.byContradiction
    intro p
    have q : mask (launch x n)=blank := by
      funext i
      exact Bool.eq_false_iff.mpr (fun b => p ⟨i,b⟩)
    exact ne (r.whole.symm.trans ((congrArg put q).trans put.blank))
  obtain ⟨i,u⟩ := a
  obtain ⟨_,lo,g⟩ := Odometer.first_spec (mask (launch x n)) i
  have t : mask (launch x n) (Odometer.first (mask (launch x n)) i)=true := by
    apply (show ∀ a : Bool, a≠false → a=true by decide) _
    intro bad
    rw [g bad,u] at bad
    contradiction
  have lead := frontAt lo t
  rw [r.whole] at lead
  exact ⟨_,lead.signal⟩

theorem resumes (h : Ready x) (n m : Nat) (lt : n<m) (p : ¬∃ d, Contact x n d) :
    ∃ d, Contact x m d := by
  have e : launch x n=seed := Classical.byContradiction (fun q => p ((detects h _).mpr q))
  obtain ⟨k,rfl⟩ : ∃ k, m=n+k := ⟨m-n,by omega⟩
  have y : launch x (n+k)=launch seed k := by rw [← e,launch,launch,launch,Nat.mul_add,add]
  obtain ⟨i,a,_⟩ := every k (by omega)
  rw [← y] at a
  exact ⟨_,a.signal⟩

end Rule30.Rotor.Front.Pair.Compass.Probe
