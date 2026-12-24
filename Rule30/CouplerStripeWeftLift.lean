import Rule30.CouplerStripeWeftTape

/-! Two zero control cells form each instruction, perform two
coupled writes and return to zero. The same protocol accepts the next
instruction with the new accumulator and latch. -/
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

def load (p : Bits) : Bits := (p.1 ^^ p.2,p.2)
def clear (p : Bits) : Bits := (p.1 || p.2,p.1 || p.2)
def tick (p z : Bits) : Bits := (gate p z.1,p.2 ^^ (z.1 || z.2))

def lift : Program → Program
  | [] => []
  | p::ps => load p::clear p::lift ps

def trace : Program → Bits → Bits
  | [],z => z
  | p::ps,z => trace ps (tick p z)

def Clean (w : Tape) (z : Bits) :=
  w 0=false ∧ w 1=false ∧ w 2=z.1 ∧ w 3=z.2

theorem start {w : Tape} (h : w 1=true) :
    Clean (act (true,true) w) (!(w 0),!(w 2 || w 3)) := by
  simp [Clean,act,gate,h]

theorem length (ps : Program) : (lift ps).length=2*ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [lift,List.length_cons,ih];omega

theorem append (a b : Program) : lift (a++b)=lift a++lift b := by
  induction a with
  | nil => rfl
  | cons p ps ih => simp only [List.cons_append,lift,ih]

theorem total (ps : Program) (z : Bits) : (trace ps z).1=fold ps z.1 := by
  induction ps generalizing z with
  | nil => rfl
  | cons p ps ih => rw [trace,ih,fold];rfl

variable {w : Tape} {z : Bits}

theorem Clean.formed (h : Clean w z) (p : Bits) :
    let a := act (load p) w
    a 0=p.1 ∧ a 1=p.2 ∧ a 2=z.1 ∧ a 3=(z.1 || z.2) := by
  obtain ⟨a,b,c,d⟩ := h
  simp [act,load,gate,a,b,c,d]

theorem Clean.written (h : Clean w z) (p : Bits) :
    Clean (act (clear p) (act (load p) w)) (tick p z) := by
  have g (u : Tape) (a : u 0=p.1) (b : u 1=p.2) (c : u 2=z.1) (d : u 3=(z.1 || z.2)) :
      Clean (act (clear p) u) (tick p z) := by
    simp only [Clean,act,a,b,c,d,clear,tick,gate]
    cases p.1 <;> cases p.2 <;> cases z.1 <;> cases z.2 <;> decide
  obtain ⟨a,b,c,d⟩ := h.formed p
  exact g _ a b c d

theorem Clean.pass (h : Clean w z) (ps : Program) :
    Clean (applyAll (lift ps) w) (trace ps z) := by
  induction ps generalizing w z with
  | nil => exact h
  | cons p ps ih => exact ih (h.written p)

end Rule30.WriteChain.Weft
