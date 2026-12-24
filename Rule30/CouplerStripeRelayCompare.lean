import Rule30.CouplerStripeRelayWave

/-! An unsigned comparison between two sparse addresses
controls two independently loaded cells. The reported date depends
only on the smaller count. All later slots remain unconstrained. -/
namespace Rule30.WriteChain.Relay
open Duplex (Bits Code Active First origin wire carrier base date signal read Report)
open Halo (Near Mark)
open Rule30.Coupler
open Coupler.Stripe (offset ray Tail Match)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def index (a b : Nat) := min a b+1
def dateOf (a b : Nat) := date (index a b)

def Inputs (p : Code) (i a b : Nat) :=
  ∀j≤index a b,tail p i j=Duplex.pair a b j

theorem Inputs.arrival {p : Code} {i a b : Nat} (h : Inputs p i a b) :
    First (tail p i) (index a b) ∧ p (i+1+index a b)=Duplex.order a b := by
  obtain ⟨f,e⟩ := Duplex.earliest a b
  have c := h (index a b) (Nat.le_refl _)
  refine ⟨⟨f.positive,fun j l => (h j (Nat.le_of_lt l)).trans (f.before j l),?_⟩,c.trans e⟩
  rw [c]
  exact f.live

structure Comparison (p : Code) (i a b : Nat) : Prop where
  report : Report (row p i) (12+6*min a b)
  addressed : read (row p i) (dateOf a b)=Duplex.order a b
  retained : ray (row p i) (dateOf a b+1) 5=(p i).1 ∧
    ray (row p i) (dateOf a b+1) 6=(p i).2
  lessEq : ray (row p i) (dateOf a b+1) 7=decide (a≤b)
  equal : ray (row p i) (dateOf a b+2) 8=decide (a=b)
  updateA : resultA p i (index a b)=((p i).1 ^^ ((p i).2 || decide (a≤b)))
  updateB : resultB p i (index a b)=((p i).2 ^^ decide (a<b))

theorem comparison {p : Code} {i a b : Nat} (h : Inputs p i a b) :
    Comparison p i a b := by
  obtain ⟨f,e⟩ := h.arrival
  have g := wave f
  have y := g.update
  rw [e] at y
  have s : (decide (a≤b) && decide (b≤a))=decide (a=b) := by
    rw [Bool.eq_iff_iff];simp;omega
  have z : (decide (a≤b) && !decide (b≤a))=decide (a<b) := by
    rw [Bool.eq_iff_iff];simp;omega
  refine ⟨?_,g.decode.trans e,⟨y.inputs.1,y.inputs.2.1⟩,
    y.inputs.2.2,y.joint.trans s,y.first,?_⟩
  · rw [show 12+6*min a b=date (index a b) by unfold date index;omega]
    exact g.report
  rw [←z]
  exact y.second

def install (r : Bits) (a b : Nat) : Code := fun j =>
  if j=1 then r else (decide (j=a+3),decide (j=b+3))

theorem launch (r : Bits) (a b : Nat) :
    let p := install r a b
    p 0=(false,false) ∧ p 1=r ∧ Inputs p 1 a b ∧ Comparison p 1 a b := by
  have e : Inputs (install r a b) 1 a b := by
    intro j _
    rw [tail,install,if_neg (by omega),Duplex.pair]
    simp;omega
  exact ⟨by simp [install],rfl,e,comparison e⟩

end Rule30.WriteChain.Relay
