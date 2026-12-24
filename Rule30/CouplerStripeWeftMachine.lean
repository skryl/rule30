import Rule30.CouplerStripeWeftLift
import Rule30.CouplerStripeWeftTrace

/-! One instruction takes two ticks. The just-written pair is
the next instruction's operand. The two control cells return to zero
on every instruction boundary. -/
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

def code (ps : Program) := (true,true)::lift ps

def input (x : Row) (j : Int) : Bits :=
  (!(x j),!(x (j+2) || x (j+3)))

def Stage (x : Row) (j : Int) (p z : Bits) : Prop :=
    let a := tape (step x) (j-1)
    Clean (tape x j) z ∧
    a 0=p.1 ∧ a 1=p.2 ∧ a 2=z.1 ∧ a 3=(z.1 || z.2) ∧
    Clean (tape (run x 2) (j-2)) (tick p z)

structure Loaded (x : Row) (m : Trailer) (ps : Program) (z : Bits) : Prop where
  fit : Fits x m (code ps)
  high : x (endAt m (code ps)+1)=true
  entry : input x (endAt m (code ps))=z

variable {x : Row} {m : Trailer} {ps : Program} {z : Bits}

theorem Loaded.status (h : Loaded x m ps z) {a b : Program} (p : ps=a++b) :
    let y := run x (1+2*a.length)
    Fits y m (lift b) ∧ Clean (tape y (endAt m (lift b))) (trace a z) := by
  have e : code ps=((true,true)::lift a)++lift b := by rw [code,p,append];rfl
  obtain ⟨f,k⟩ := h.fit.prefix e
  rw [List.length_cons,length,Nat.add_comm] at f k
  have g : Clean (act (true,true) (tape x (endAt m (code ps)))) z := by
    rw [←h.entry,input]
    have v := start (w:=tape x (endAt m (code ps))) h.high
    simp only [tape,Int.natCast_zero,Int.add_zero] at v
    exact v
  dsimp only
  rw [k,applyAll]
  exact ⟨f,g.pass _⟩

theorem Loaded.stage (h : Loaded x m ps z) {a b : Program} {p : Bits}
    (e : ps=a++p::b) :
    Stage (run x (1+2*a.length)) (endAt m (lift (p::b))) p (trace a z) := by
  obtain ⟨f,c⟩ := h.status e
  have d := c.formed p
  have g := c.written p
  rw [lift] at f c d g ⊢
  obtain ⟨_,u⟩ := f.prefix (a:=[load p]) (b:=clear p::lift b) rfl
  obtain ⟨_,v⟩ := f.prefix (a:=[load p,clear p]) (b:=lift b) rfl
  unfold Stage
  dsimp only
  refine ⟨c,?_⟩
  rw [show endAt m (load p::clear p::lift b)-1=endAt m (clear p::lift b) by rw [edge];omega,
    show endAt m (load p::clear p::lift b)-2=endAt m (lift b) by rw [edge,edge];omega]
  rw [show step (run x (1+2*a.length))=run (run x (1+2*a.length)) [load p].length from rfl,u,
    show run (run x (1+2*a.length)) 2=run (run x (1+2*a.length)) [load p,clear p].length from rfl,v]
  exact ⟨d.1,d.2.1,d.2.2.1,d.2.2.2,g⟩

end Rule30.WriteChain.Weft
