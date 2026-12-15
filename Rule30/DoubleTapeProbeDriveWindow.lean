import Rule30.DoubleTapeProbeDrive

/-! The hold windows arise on a finite patch with period-101
stock to its east. The four cells under a chosen high tap are
free. A command returns at every eighth spacing of this tap. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive
open Ruler Supply
set_option Elab.async false

structure High (x : Row) (k : Nat) : Prop where
  high : x (tap k)=true
  top : ∀ j>tap k, x j=zero j

def prepare (k : Nat) (v : Reg) (y : Row) : Row := fun j =>
  if j>tap k then zero j else if j=tap k then true else
  if j=tap k-1 then v.a else if j=tap k-2 then v.b else
  if j=tap k-3 then v.c else if j=tap k-4 then v.d else y j

def spacing (k : Nat) := 8*stage k
def openAt (x : Row) (k m : Nat) := frame x (spacing k*m)

variable {x : Row} {k q n m : Nat}

theorem prepare.ready (k : Nat) (v : Reg) (y : Row) :
    High (prepare k v y) k ∧ view (prepare k v y) (tap k)=v := by
  refine ⟨⟨if_neg (by omega) |>.trans (if_pos rfl),fun j l => if_pos l⟩,?_⟩
  unfold view prepare
  simp (disch := omega) only [if_pos,if_neg,if_true]

theorem atHigh (k : Nat) : High (atStage k) k :=
  ⟨(Supply.driver.visit k).1,(Supply.driver.visit k).2.1⟩

theorem High.hold (h : High x k) : Quiet x (tap k) (Supply.span k) := by
  apply blank.mp
  intro j l u
  rw [h.top _ l]
  exact zero.edge.2 _ (by have := (Supply.span.bounds k).1;omega)

private theorem twice {j : Int} {p : Nat} (g : ∀ i≥j, frame x p i=x i) :
    ∀ i≥j-1, frame x (p+p) i=x i := by
  intro i l
  rw [Ruler.add]
  by_cases e : frame x p i=x i
  · have f : ∀ s≥i, frame x p s=x s := by
      intro s u
      by_cases b : s=i
      · subst s;exact e
      exact g _ (by omega)
    exact (Ruler.same f _ _ (Int.le_refl _)).trans e
  have d : Rightmost (frame x p) x i := ⟨e,fun s hi => g _ (by omega)⟩
  exact (show ∀ a b c : Bool, a≠b → b≠c → a=c by decide) _ _ _ (Ruler.front d p).1 e

theorem High.restore (h : High x k) (m : Nat) :
    ∀ j≥tap k-2, openAt x k m j=x j := by
  have eq : ∀ j≥tap k, x j=atStage k j := by
    intro j l
    by_cases e : j=tap k
    · rw [e,h.high,(atHigh k).high]
    exact (h.top j (by omega)).trans ((atHigh k).top j (by omega)).symm
  have rt : ∀ j≥tap k, frame x (stage k+stage k) j=x j := by
    intro j l
    rw [Ruler.same eq _ _ l,eq _ l,←stage.next]
    unfold atStage Supply.visit
    rw [←Ruler.add,Nat.add_comm,Ruler.add]
    exact (Ruler.front (rays (k+1)) _).2 j (by have := rays.lower k;omega)
  have a : ∀ j≥tap k-2, frame x (spacing k) j=x j := by
    rw [spacing,show 8*stage k=(stage k+stage k+(stage k+stage k))+
        (stage k+stage k+(stage k+stage k)) by omega,
        show tap k-2=tap k-1-1 by omega]
    exact twice (twice rt)
  induction m with
  | zero => rw [openAt,Nat.mul_zero,Ruler.origin];exact fun _ _ => rfl
  | succ m ih =>
    intro i l
    rw [openAt,Nat.mul_succ,Ruler.add]
    exact (Ruler.same ih _ _ l).trans (a _ l)

theorem High.opening (h : High x k) (m : Nat) :
    High (openAt x k m) k ∧
    (view (openAt x k m) (tap k)).a=(view x (tap k)).a ∧
    (view (openAt x k m) (tap k)).b=(view x (tap k)).b :=
  ⟨⟨(h.restore m _ (by omega)).trans h.high,
    fun j l => (h.restore m _ (by omega)).trans (h.top _ l)⟩,
    h.restore m _ (by omega),h.restore m _ (by omega)⟩

theorem High.run (h : High x k) (m n : Nat) (l : 2*n≤Supply.span k)
    (cmd : (view x (tap k)).a=(view x (tap k)).b) :
    let z := openAt x k m
    let j := tap k
    (view (frame z (2*n)) j).value=((view z j).value+n*delta (view x j).a)%4 := by
  obtain ⟨e,a,b⟩ := h.opening m
  dsimp only
  rw [←a]
  exact signed e.hold l e.high (a.trans (cmd.trans b.symm))

theorem unlimited (v : Reg) (y : Row) (n m : Nat) (cmd : v.a=v.b) :
    let k := 4*n
    let j := tap k
    let x := prepare k v y
    let z := openAt x k m
    (view (frame z (2*n)) j).value=((view z j).value+n*delta v.a)%4 := by
  obtain ⟨h,d⟩ := prepare.ready (4*n) v y
  have l : 2*n≤Supply.span (4*n) := by
    rw [show 4*n=2*(2*n) by omega]
    exact Supply.span.unbounded _
  have a := h.run m n l (by rw [d,cmd])
  dsimp only at a
  rw [d] at a
  exact a

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive
