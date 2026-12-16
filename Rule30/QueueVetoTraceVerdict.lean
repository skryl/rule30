import Rule30.QueueVetoTraceInstrument

/-! The two independent interventions at every gate are causal
all the way to the stationary verdict. -/
namespace Rule30.QueueVeto.Frontier.Trace
open Rotor.Front.Pair.Compass hiding bit
open Queue.Tower.Sentry.Canal hiding first
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)
open Copper.Pad (program first second)
open CyclicScan
open Parity (bit odd total)
open Repetition

variable (w : Word) (b sel : Bool) (u : Edits)

theorem prepared (g : u.length=w.length) :
    Ready w b (record w b sel u) (result w b sel u) := by
  obtain ⟨q,f⟩ := far w b
  have d := address w b
  have o : (1:Int)<origin w.length := by unfold origin;omega
  have a := cropped w b sel u (ready w.length)
  have h := release w b sel u g
  have c : cut w.length≤0 := by unfold cut;omega
  have z : (fixed w b).tick=base w b+flight w.length := rfl
  refine ⟨?_,synchronized w b sel u g,?_,?_⟩
  · intro t l
    have e := prior fixed w b t (by omega)
    have m (i : Int) (p : i≤1) : record w b sel u t i=clean w b t i := by
      rw [record]
      split
      · rfl
      rw [ordinary _ _ _ _ _ _ (by unfold base at l;omega),Nat.add_sub_of_le (by omega)]
    rw [atZero,hit] at e ⊢
    rw [m _ (by omega),m _ (by omega)]
    exact e
  · intro i l
    rw [base,atTime]
    by_cases k : i<offset w b+(cut w.length+↑(ready w.length))
    · apply ordinary
      unfold cut at k
      omega
    let j := i-offset w b
    have t : cut w.length+↑(ready w.length)≤j := by unfold j;omega
    have r : j<↑(ready w.length) := by unfold j;omega
    rw [show i=offset w b+j by unfold j;omega,a _ t,h.1 _ r]
    have p := cropped w b false (List.replicate w.length (false,false)) (ready w.length)
    rw [←atTime,autonomous] at p
    exact (p _ t |>.trans ((release w b false _ (List.length_replicate ..)).1 _ r)).symm
  rw [base,atTime,q,a _ (by omega)]
  exact h.2

theorem verdict (g : u.length=w.length) :
    Finish w b (record w b sel u) (bit w b ^^ sel ^^ score u) :=
  (prepared w b sel u g).result

end Rule30.QueueVeto.Frontier.Trace
