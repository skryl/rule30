import Rule30.CouplerStripeWeftRoute
import Rule30.CouplerStripeWeftExample

/-! A finite initial row, arbitrary instructions and count, and
two independently chosen addresses. The same physical program runs
on every visit up to and including the first answer. -/
namespace Rule30.WriteChain.Weft
open Duplex (Bits Code Active First origin wire carrier base date signal read Report)
open Halo (Near)
open Dock (current turn shift slot)
open Splice (pin steps arm pause clock drive writeTime result aligned source span)
open Strip
open Rule30.Coupler
open Coupler.Stripe (offset ray Tail Match)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

structure Execution (x : Row) (m : Trailer) (ps : Program) (z : Bits) : Prop where
  stages : ∀a p b,ps=a++p::b →
    Stage (run x (1+2*a.length)) (endAt m (lift (p::b))) p (trace a z)
  first : m.side=false → Dock.Countdown (run x (1+2*ps.length)) m.count (fold ps z.1)
  second : m.side=true → (trace ps z).1=false →
    Dock.Countdown (run x (1+2*ps.length)) m.count (trace ps z).2

variable {x : Row} {m : Trailer} {ps : Program} {z : Bits} {d : Nat} {old : Bool}

theorem Loaded.execute (h : Loaded x m ps z) : Execution x m ps z := by
  refine ⟨fun _ _ _ e => h.stage e,?_,?_⟩
  · intro e
    cases m with
    | mk n side =>
      change side=false at e
      subst side
      exact h.commit.2.2.2
  intro e u
  cases m with
  | mk n side =>
    change side=true at e
    subst side
    exact (h.latch u).2.2

theorem finite (h : Cycle (pack m ps old) (cells m ps) d) (a b : Nat) :
    (∀i<(10:Int)-↑(cells m ps),setup m ps old d a b i=false) ∧
    Tail (setup m ps old d a b) Stripe.blank ↑(Bank.extent d (2*a) (2*b+1)) := by
  constructor
  · intro i l
    rw [setup,Bank.encode,if_pos (by omega),pack,if_pos l]
  rw [setup,Bank.layout h.1]
  exact Bank.ends _ _ _ _

theorem regular (m : Trailer) (ps : Program) :
    1+2*ps.length+clock (steps m.count)+8<Bank.period (cells m ps) := by
  rw [Bank.period]
  generalize e : (2:Nat)^cells m ps=u
  have a := Nat.lt_two_pow_self (n:=cells m ps)
  rw [e,cells,Splice.position,code,List.length_cons,length] at a
  unfold clock steps
  cases s : m.side <;> simp [s,Bool.toNat] at a <;> omega

theorem result (h : Cycle (pack m ps old) (cells m ps) d) (a b : Nat) :
    let y := setup m ps old d a b
    (∀t<Bank.endAt d a b,run y t (↑t+11)=true ↔ t+1=Bank.endAt d a b) ∧
    (∀j≤Bank.count a b,Execution (view y (Bank.visit d j) m ps) m ps (initial old)) ∧
    Execution (view y (Bank.endAt d a b) m ps) m ps (joined old (Bank.test a b)) :=
  ⟨signaled h a b,fun _ l => (waiting h a b _ l).execute,(launch h a b).execute⟩

theorem repeatPass (m : Trailer) (ps : Program) (old : Bool) (j : Nat) :
    let t := Bank.visit (cells m ps) j
    Execution (view (Bank.idle (pack m ps old)) t m ps) m ps (initial old) :=
  (absent (uniform _ (enough m ps)) j).execute

end Rule30.WriteChain.Weft
