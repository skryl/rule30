import Rule30.BobbinLogicTailPrimeEpochReleaseWake
import Rule30.TransitLagGate

/-!
Each pair of independently loaded lower addresses can supply a
signed AND into the generated high bit. The auxiliary lower word
is fixed for all four settings of the pair and both formula results.
The result recurs and controls a subsequent physical operation.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Indexed
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open SixPulse Command Release
open Rule30.Pulse.Five (Formula)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

namespace West
open Rule30.Transit
set_option maxHeartbeats 900000

variable {α : Type} {a b i : Nat}

def table (i : Nat) := Lag.lookup (Transit.Wake.phase Transit.Wake.seed 8)
  (Transit.Wake.phase Transit.Wake.seed 8) i

theorem combine (r : Formula α) (i : Nat) (w : Arithmetic.Tape) (v : α → Bool) :
    Carrier.ray (install r i w v) (start r+4) (Transit.Wake.site i)=
      (r.eval v ^^ table i w) := by
  have h := values r i w v 1 i (Nat.le_refl _)
  have l : Arithmetic.Agree i (Transit.Wake.loadedWord w i (r.eval v)) w :=
    fun j e => if_neg (by omega)
  dsimp only [Arithmetic.iterate,id_eq,Transit.Wake.update4,Lag.advance] at h
  rw [Lag.lookup.low _ _ _ _ _ l,
    Transit.Wake.loadedWord,if_pos rfl] at h
  exact h

theorem recurrence (r : Formula α) (i : Nat) (w : Arithmetic.Tape) (v : α → Bool) (k : Nat) :
    let x := install r i w v
    let t := start r+(4+Transit.Wake.clock i*2*(k+1))
    let j := Transit.Wake.site i
    let b := r.eval v ^^ table i w
    Carrier.ray x t j=b ∧ Carrier.ray x (t+1) (j+2)=(!b) ∧
    Carrier.ray x (t+2) (j+3)=(b && !Carrier.ray x (t+1) (j+3)) := by
  let d := Transit.Wake.clock i*2*(k+1)
  have l : Transit.Wake.clock i<4+d := by
    unfold d;rw [Nat.mul_succ];omega
  have g := use r i w v (4+d) l
  have t := (landed r i w v).rail.double.multiple (k+1)
  have e := t.after 4 (Transit.Wake.site i) (Int.le_refl _)
  rw [←Carrier.add,←Carrier.add,←Carrier.add] at e
  rw [combine] at e
  dsimp only at g
  rw [e] at g
  exact ⟨e,g⟩

theorem selectable (lt : a<b) (hi : b<i) :
    ∃ (w : Arithmetic.Tape) (l p c : Bool),
      ∀ (r : Formula α) (v : α → Bool) (u d : Bool) (k : Nat),
      let h := Lag.branch w a b u d
      let x := install r i h v
      let n := start r
      let t := n+(4+Transit.Wake.clock i*2*(k+1))
      let j := Transit.Wake.site i
      let out := r.eval v ^^ (c ^^ ((u ^^ l) && (d ^^ p)))
      Carrier.ray x n (Transit.Wake.site a)=u ∧ Carrier.ray x n (Transit.Wake.site b)=d ∧
      Carrier.ray x n j=r.eval v ∧ Carrier.ray x (n+4) j=out ∧
      Carrier.ray x t j=out ∧ Carrier.ray x (t+1) (j+2)=(!out) ∧
      Carrier.ray x (t+2) (j+3)=(out && !Carrier.ray x (t+1) (j+3)) := by
  have f := Transit.Wake.seed.mark.digital 8
  obtain ⟨w,l,p,c,t⟩ := Lag.gate (Lag.lookup.odd f f i) lt hi
  refine ⟨w,l,p,c,?_⟩
  intro r v u d k h x n q j out
  have g := landed r i h v
  have t₀ : table i h=(c ^^ ((u ^^ l) && (d ^^ p))) := t u d
  refine ⟨(g.word a (by omega)).1.trans ?_,(g.word b hi).1.trans ?_,
    g.value,(combine r i h v).trans (congrArg (r.eval v ^^ ·) t₀),?_⟩
  · exact if_pos rfl
  · rw [show h=Lag.branch w a b u d by rfl,Lag.branch,if_neg (by omega),if_pos rfl]
  have y := recurrence r i h v k
  dsimp only at y
  rw [t₀] at y
  exact y

end West

end Field.Pair.Prime.Epoch.Half.Memory.Indexed
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
