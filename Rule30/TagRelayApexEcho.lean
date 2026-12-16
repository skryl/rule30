import Rule30.TagRelayApexMirror
import Rule30.TagRelayApexStream

/-! Variable sequences of stationary commands. At every ordinary tick, the two sensor readings disagree exactly for a visit with one marked phase. The commands may merge labels. -/
namespace Rule30.TagRelay.Apex
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)


namespace Echo
open Stream (Program clock state)

def Audible (c : Command) :=
  2115<c.cost ∧
  (∀{x y : Row} {i : Nibble}, Ready x (c.tape y) i → run x 2115 sensor=decide (i=5)) ∧
  (∀{x v y : Row} {i a : Nibble} {t : Nat}, Ready x (c.tape y) i → Ready v (c.tape y) a →
    t≤c.cost → t≠2115 → run x t sensor=run v t sensor)

theorem landing (f : Finish) (k : Nat) : Audible (f.command k) := by
  refine ⟨by change 2115<period k;unfold period;omega,?_,?_⟩
  · intro x y i g
    exact signal (y:=f.west (carry k y)) g (far k)
  intro x v y i a t g h l d
  exact f.other (k:=k) (y:=y) g h l d

theorem basic (k : Nat) : Audible (command k) := landing home k

def sample (p : Program) (n : Nat) := clock p n+2115

variable {x v y : Row} {p : Program} {i a : Nibble} {n t : Nat}

theorem locate (p : Program) (t : Nat) :
    ∃n,clock p n≤t ∧ t<clock p (n+1) := by
  have bound : t<clock p (t+1) := by
    rw [Stream.clock_eq]
    have := Stream.size_ge p 0 (t+1)
    omega
  suffices ∀m,t<clock p m → ∃n,clock p n≤t ∧ t<clock p (n+1) from this _ bound
  intro m
  induction m with
  | zero => simp [clock]
  | succ m ih =>
    intro e
    by_cases u : clock p m≤t
    · exact ⟨m,u,e⟩
    exact ih (by omega)

theorem resume (g : Ready x (Stream.tape p 0) i) (n : Nat) :
    Ready (run x (clock p n)) ((p n).tape (Stream.tape p (n+1))) (state p i n) :=
  ⟨(Stream.resume g n).base.trans (Stream.installed p n),(Stream.resume g n).word⟩

theorem mark (ok : ∀r,Audible (p r)) (g : Ready x (Stream.tape p 0) i) (n : Nat) :
    run x (sample p n) sensor=decide (state p i n=5) := by
  rw [sample,run_add]
  exact (ok n).2.1 (resume g n)

theorem trace (ok : ∀r,Audible (p r)) (g : Ready x (Stream.tape p 0) i)
    (h : Ready v (Stream.tape p 0) a) (t : Nat) :
    run x t sensor≠run v t sensor ↔
      ∃n,t=sample p n ∧ (state p i n=5 ↔ state p a n≠5) := by
  constructor
  · intro ne
    obtain ⟨n,l,u⟩ := locate p t
    rw [clock] at u
    have e : t=sample p n := by
      apply Classical.byContradiction; intro b
      apply ne
      unfold sample at b
      rw [show t=clock p n+(t-clock p n) by omega,run_add,run_add v]
      exact (ok n).2.2 (resume g n) (resume h n) (by omega) (by omega)
    refine ⟨n,e,?_⟩
    rw [e,mark ok g,mark ok h] at ne
    by_cases s : state p i n=5 <;> by_cases z : state p a n=5 <;> simp_all
  rintro ⟨n,rfl,e⟩
  rw [mark ok g,mark ok h]
  by_cases s : state p i n=5 <;> by_cases z : state p a n=5 <;> simp_all

theorem quiet (ok : ∀r,Audible (p r)) (g : Ready x (Stream.tape p 0) i)
    (h : Ready v (Stream.tape p 0) a) :
    (∀t,run x t sensor=run v t sensor) ↔
      ∀n,(state p i n=5 ↔ state p a n=5) := by
  constructor
  · intro e n
    have w := e (sample p n)
    rwa [mark ok g,mark ok h,decide_eq_decide] at w
  intro e t
  apply Classical.byContradiction; intro b
  obtain ⟨n,_,u⟩ := (trace ok g h t).mp b
  rw [e] at u
  exact iff_not_self u

end Echo


end Rule30.TagRelay.Apex
