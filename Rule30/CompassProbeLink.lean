import Rule30.CompassProbePass

/-!
A write can control the first contact of another scan. The comparison
allows an arbitrary lower suffix on each run, including cells touched
between the two passages.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Probe
open Ruler

def Above (x y : Row) (s : Nat) := ∀ j>loc s, x j=y j

variable {x y : Row} {n m d e s : Nat}

theorem Above.later (h : Above x y s) (t : Nat) : Above (frame x t) (frame y t) s := by
  intro j hj
  exact same (a:=loc s+1) (fun _ k => h _ (by omega)) _ _ (by omega)

theorem Above.parity (h : Above x y s) (t : Nat) :
    frame x t (loc s)=frame y t (loc s) ↔ x (loc s)=y (loc s) := by
  constructor
  · intro u
    by_cases e : x (loc s)=y (loc s)
    · exact e
    exact False.elim ((front (x:=x) (y:=y) (j:=loc s) ⟨e,h⟩ t).1 u)
  intro e
  apply same (a:=loc s) _ t _ (Int.le_refl _)
  intro j hj
  by_cases p : j=loc s
  · rwa [p]
  exact h j (by omega)

theorem Above.near (h : Above y x s) (a : Lead x d) (l : d<s) : Lead y d := by
  constructor
  · rw [h _ (by unfold loc;omega),a.mark]
  intro j hj b
  exact (h _ (by unfold loc at *;omega)).trans (a.right _ hj b)

theorem shifted (r : Rightmost y x (loc s)) (a : Lead x d) (l : s<d) :
    Lead y s := by
  constructor
  · have b := r.1
    rw [a.right _ (by unfold loc;omega) (by unfold loc;omega)] at b
    exact (show ∀ i k : Bool, i≠k → i=(!k) by decide) _ _ b
  intro j hj b
  exact (r.2 _ hj).trans (a.right _ (by unfold loc at *;omega) b)

theorem Above.matching (h : Above y x (Probe.target x d)) :
    Probe.target y d=Probe.target x d := by
  have a := Probe.target.bounds x d
  have p := h (loc d) (by unfold loc;omega)
  have q := h (loc d-1) (by unfold loc;omega)
  rw [Probe.target,offset,p,q,Probe.target,offset]
  by_cases b : x (loc d)=x (loc d-1)
  · have g : d+2<Probe.target x d := by
      rw [Probe.target,offset,route,if_neg (by simp [b])]
      split <;> omega
    rw [h (loc d-2) (by unfold loc;omega)]
  simp [route,b]

theorem Above.pass (h : Above y x (target (launch x n) d))
    (a : Lead (launch x n) d) : Pass y n d (target (launch x n) d) := by
  have b := target.bounds (launch x n) d
  have g : Above (launch y n) (launch x n) (target (launch x n) d) := h.later _
  have p := g.near a (by omega)
  have q := p.pass
  rw [g.matching] at q
  exact q

theorem Above.output (h : Above y x s) :
    written y n d s=written x n d s ↔ y (loc s)=x (loc s) := by
  rw [written,written,raw.view,raw.view,launch,launch,← add,← add,h.parity]

theorem Above.sample (h : Above y x s) :
    peek y m s=peek x m s ↔ y (loc s)=x (loc s) := by
  rw [peek.window,peek.window,window,window,launch,launch,← add,← add,h.parity]

theorem Above.transfer (h : Above y x s) (a : Lead (launch x m) e) (l : s<e) :
    (∀ k<s, peek y m k=label k) ∧
    (peek y m s=label s ↔ written y n d s=written x n d s) ∧
    (Contact y m s ↔ written y n d s≠written x n d s) := by
  have low : ∀ k<s, peek y m k=label k := by
    intro k hk
    rw [peek.window,window,launch,← add,h.later _ _ (by unfold loc;omega),add]
    exact a.contact.1 k (by omega)
  have known : peek x m s=label s := by rw [peek.window];exact a.contact.1 s l
  have eq : peek y m s=label s ↔ written y n d s=written x n d s := by
    rw [← known,h.sample,h.output]
  refine ⟨low,eq,?_⟩
  rw [Ne,← eq,Contact,and_iff_right low]
  exact (show ∀ a b : Bool, a=(!b) ↔ a≠b by decide) _ _

theorem link (n m d e : Nat) (a : Lead (launch x n) d) (b : Lead (launch x m) e)
    (l : target (launch x n) d<e) :
    let s := target (launch x n) d
    Pass x n d s ∧ Pass x m e (target (launch x m) e) ∧
    ∀ y, Above y x s →
      Pass y n d s ∧
      (∀ k<s, peek y m k=label k) ∧
      (peek y m s=label s ↔ written y n d s=written x n d s) ∧
      (Contact y m s ↔ written y n d s≠written x n d s) := by
  exact ⟨a.pass,b.pass,fun _ h => ⟨h.pass a,h.transfer b l⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Probe
