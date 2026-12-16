import Rule30.CouplerReedClock
import Rule30.CopperFlagReturn

/-! The same approach and strip estimates apply when the phase-four
sender is replaced by the phase-two NAND sender. -/
namespace Rule30.Coupler.Reed
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open QueueVeto.Contact (Onset)
open Copper
open Loop (Setup evolve)
open Flag (span entry roof pos medium rank header offset lag pin)
open Ruler (frame)
open DoubleTape (Returns)

variable {x : Row} (q : Setup)

theorem approach
    (blank : ∀ t i, roof q+↑(t : Nat)<i → run x t i=false)
    (exposed : ∀ i, pos q.k<i → run x (entry q) i=medium q.k i) :
    Prepared x (span q) := by
  obtain ⟨g,j,e⟩ := Flag.offsetRange q.k
  apply prepare (a:=entry q) (d:=287-offset q.k) (by omega)
  · intro u z
    exact blank u _ (by unfold Flag.roof;omega)
  intro u h l
  have a : run x u (-287)=run (medium q.k) (u-entry q) (-287) := by
    conv => lhs;rw [show u=entry q+(u-entry q) by omega,run_add]
    exact light_cone (fun i f _ => exposed i (by rw [Flag.position,pin];omega))
  rw [a,medium,evolve,
    show (-287:Int)+↑(offset q.k)=0-↑(287-offset q.k : Nat) by omega,Flag.anchorLower]

theorem fromEast (u : ∀i, pin q<i → x i=Flag.start q true i) :
    Prepared x (span q) := by
  apply approach q
  · intro t i g
    have z : run x t i=run (Flag.start q true) t i :=
      light_cone fun j l _ => u j (by have := Flag.strict q;omega)
    exact z.trans (Flag.earlyBlank q true _ _ g)
  intro i l
  have z : run x (entry q) i=run (Flag.start q true) (entry q) i :=
    light_cone fun j a _ => u j (by rw [Flag.position] at l;omega)
  exact z.trans (Flag.exposed q true i l)

set_option exponentiation.threshold 2048
set_option maxRecDepth 6000

theorem deep (h : 2^600∣q.w)
    (r : Rightmost (frame x (128*2^rank q.k)) x (pin q))
    (i : Int) (l : -1268≤i) :
    run x (span q) i=x (i-↑(span q)) := by
  obtain ⟨j,e⟩ := h
  have m : span q=128*2^rank q.k*2^1300*j := by
    rw [span,e,show 1300=700+600 by decide,Nat.pow_add]
    simp only [Nat.mul_assoc]
  have f : Returns x (pin q+1) (128*2^rank q.k) := fun k s => r.2 _ (by omega)
  have z := (f.deep 1300).repeatAt j 0 (i-↑(span q)) (by unfold pin;omega)
  rw [Nat.add_zero,Ruler.origin,←m] at z
  rw [frame,Int.sub_add_cancel] at z
  exact z

theorem transfer {y : Row} (h : ∀i, -1268≤i → run x (span q) i=y i)
    (u : Nat) (l : u≤981) : run x (span q+u) (-287)=run y u (-287) := by
  rw [run_add]
  exact light_cone fun i a _ => h i (by omega)

end Rule30.Coupler.Reed
