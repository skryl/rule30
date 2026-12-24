import Rule30.CouplerStripeWeftChain

/-! The complete right-hand tape after every prefix, the
physical operands at the next instruction and the final countdown. -/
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

variable {x : Row} {m : Trailer} {ps : Program}

theorem Fits.prefix (h : Fits x m ps) {a b : Program} (e : ps=a++b) :
    Fits (run x a.length) m b ∧
      tape (run x a.length) (endAt m b)=applyAll a (tape x (endAt m ps)) := by
  subst ps
  induction a generalizing x with
  | nil => exact ⟨h,rfl⟩
  | cons c a ih =>
    rw [List.cons_append] at h
    have g := ih h.next
    rw [List.length_cons,Nat.add_comm,run_add,List.cons_append,applyAll,←h.operate]
    exact g

theorem Fits.tail (h : Fits x m ps) :
    (∀i : Int,-1≤i → i<↑(pin m.count)-2-↑m.side.toNat → run x ps.length i=seed (arm m.count false []) i) ∧
    tape (run x ps.length) (↑(pin m.count)-2-↑m.side.toNat)=applyAll ps (tape x (endAt m ps)) := by
  obtain ⟨a,b⟩ := h.prefix (a:=ps) (b:=[]) (List.append_nil _).symm
  unfold Fits endAt at a
  simp only [List.length_nil,Int.natCast_zero,Int.add_zero,Int.sub_zero,chain] at a
  rw [endAt,List.length_nil,Int.natCast_zero,Int.add_zero] at b
  exact ⟨a,b⟩

theorem Fits.literal (h : Fits x m ps) (a b : Program) (p : Bits)
    (e : ps=a++p::b) :
    let y := run x a.length
    let j := endAt m (p::b)
    y (j-2)=p.1 ∧ y (j-1)=p.2 ∧ y j=fold a (x (endAt m ps)) ∧
      step y (j-1)=gate p (y j) ∧
      step y j=(p.2 ^^ (y j || y (j+1))) := by
  obtain ⟨u,v⟩ := h.prefix e
  have g := congrFun v 0
  rw [tape,Int.natCast_zero,Int.add_zero,answer,tape,Int.natCast_zero,Int.add_zero] at g
  obtain ⟨c,d⟩ := u.operands
  refine ⟨c,d,g,?_,?_⟩
  · dsimp only
    rw [step,Int.sub_add_cancel,show endAt m (p::b)-1-1=endAt m (p::b)-2 by omega,c,d]
    rfl
  dsimp only
  rw [step,d]
  rfl

end Rule30.WriteChain.Weft
