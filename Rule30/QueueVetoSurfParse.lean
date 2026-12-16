import Rule30.QueueVetoSurfPayload
import Rule30.QueueVetoRidgeParse

/-! Recover both control bits and the entire payload from one
board. The same data bits reappear at their write and subsequent
head contacts on every surviving orbit. -/
namespace Rule30.QueueVeto.Surf
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open Swell (answer due)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)

def rawIndex (j : Nat) := 2*(2*j+1)

theorem rawSymbol {w : Word} {j : Nat} {v : Bool} (h : w[j]?=some v) :
    (body w)[rawIndex j]?=some v :=
  Ridge.pairAt (Ridge.rawSymbol w h)

variable (a b : Bool) (w : Word)

theorem parsed (n : Nat) (l : w.length<n) :
    Ridge.parse (fun j => value a b w j 0) n=some w := by
  apply Ridge.decode _ _ _ l
  intro j v h
  exact present a b w (Ridge.pairAt h)

theorem readback (n : Nat) (l : w.length<n) (g : answer a b=false) :
    Ridge.parse (fun j => value a b w j (readTime a b w j)) n=some w := by
  apply Ridge.decode _ _ _ l
  intro j v h
  exact read a b w (Ridge.pairAt h) g

theorem sameStream {a b c d : Bool} {w z : Word} (h : row a b w=row c d z) :
    (fun j => value a b w j 0)=(fun j => value c d z j 0) := by
  funext j
  have t := edge a b w (slot j)
  rw [h] at t
  unfold value location axis rank
  rw [if_neg (by unfold slot;omega),if_neg (by unfold slot;omega),h,
    t.unique (edge _ _ _ _)]

theorem injective {a b c d : Bool} {w z : Word} (h : row a b w=row c d z) :
    a=c ∧ b=d ∧ w=z := by
  obtain ⟨e,f⟩ := pins a b w
  rw [h,(pins c d z).1] at e
  rw [h,(pins c d z).2] at f
  have u := parsed a b w (w.length+z.length+1) (by omega)
  rw [sameStream h,parsed _ _ _ _ (by omega)] at u
  exact ⟨e.symm,f.symm,(Option.some.inj u).symm⟩

theorem stored {j : Nat} {v : Bool} (z : w[j]?=some v) (h : answer a b=false) :
    let r := rawIndex j
    440≤axis a b w r ∧ value a b w r 0=v ∧ value a b w r (writeTime w)=v ∧
      writeTime w+2^(8+4*w.length)≤readTime a b w r ∧ value a b w r (readTime a b w r)=v := by
  have p := rawSymbol z
  exact ⟨(chosen a b w p).2,present a b w p,mask a b w p,margin a b w h _,read a b w p h⟩

end Rule30.QueueVeto.Surf
