import Rule30.DoubleTapePentBank
import Rule30.DoubleTapePentReportCode

/-!
The same arithmetic segments run under an infinite stream and
under a finite report, starting at any limb offset in either case.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Arithmetic
open Two.Feedback
set_option Elab.async false

structure Track (p : Stream) (q : State) (x : Row) (n : Nat) : Prop where
  mode : ∀ j≤n, Mode (run x (Stream.clock p j)) (Stream.state p q j)
  load : ∀ j<n, ∃ y, Down (run x (Stream.clock p j)) ((p j).make y)

def Segment (p : Stream) (i : Nat) (u : Bank) := ∀ j<u.n, p (i+j)=u.script j

namespace Track

theorem finite (p : Stream) (q : State) (n : Nat) : Track p q (Report.word p n q) n := by
  refine ⟨fun _ le => (Report.prepared le p q).2,?_⟩
  intro j lt
  have d := (Report.prepared (Nat.le_of_lt lt) p q).1
  rw [Report.lower_next lt] at d
  exact ⟨_,d⟩

theorem infinite (p : Stream) (q : State) (n : Nat) : Track p q (Stream.input p q) n :=
  ⟨fun j _ => (Stream.execute p q j).1.2,fun j _ => ⟨_,(Stream.execute p q j).1.prepared⟩⟩

end Track

variable {p : Stream} {q : State} {x : Row} {u : Bank} {i j n : Nat}

theorem Segment.clock (e : Segment p i u) (le : j≤u.n) :
    Stream.clock p (i+j)=Stream.clock p i+8756*j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [←Nat.add_assoc,Stream.clock,ih (by omega),e _ (by omega),u.duration,Nat.mul_succ,
      Nat.add_assoc]

theorem Segment.phase (e : Segment p i u) (q : State) (le : j≤u.n) :
    Stream.state p q (i+j)=u.state (Stream.state p q i) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [←Nat.add_assoc,Stream.state,e _ (by omega),ih (by omega)]
    rfl

theorem Track.measured (h : Track p q x n) (e : Segment p i u) (le : i+u.n≤n) :
    let y := run x (Stream.clock p i)
    let a := Stream.state p q i
    u.trace y a u.n ∧ Mode (run y u.time) (u.next a) := by
  refine ⟨?_,?_⟩
  · intro j lt
    obtain ⟨v,a⟩ := h.load (i+j) (by omega)
    have b := h.mode (i+j) (by omega)
    rw [e.clock (Nat.le_of_lt lt),run_add,e _ lt] at a
    rw [e.clock (Nat.le_of_lt lt),run_add,e.phase q (Nat.le_of_lt lt)] at b
    exact (Limb.send (u:=u.limb j) (low:=decide (j=0)) a b).1
  have b := h.mode (i+u.n) le
  rw [e.clock (Nat.le_refl _),run_add,e.phase q (Nat.le_refl _)] at b
  exact b

theorem Track.charge (h : Track p q x n) (e : Segment p i u) (le : i+u.n≤n) :
    let y := run x (Stream.clock p i)
    let a := Pent.read y
    u.word y Five.Fourth.source=u.bits ∧
    (value (u.word y (Limb.write 3))+a.val)%u.modulus=u.amount ∧
    Pent.read (run y u.time)=Limb.failed a u.amount := by
  obtain ⟨r,m⟩ := h.measured e le
  dsimp only
  rw [(h.mode i (by omega)).readout,m.readout]
  exact ⟨(Bank.written r).1,Bank.charged r,u.completed _⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Arithmetic
