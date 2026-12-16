import Rule30.CopperGuardShadow

/-!
The nine-site protected interface survives splices at arbitrary
phases. This argument allows an entire replacement eastern half
line at any chosen time.
-/
namespace Rule30.Copper.GuardShadow
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock raw)
open Queue.Binary (age body)
open Queue.Flare (Base gate terminal Socket same inspect)
open Queue.Flare.Mill (slide slideRun)
open CTS (Program)
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (elapsed Loaded Move parse)
open Queue.Flare.Focus (train)
open DoubleRelay.Bobbin
open GuardChime
open GuardPrompt (site ray basis)

open Queue.Flare (Band shield Fixed Valid fixed back)
open Center.Reverse (word)

def Wall (x : Row) (t : Nat) := Band x 6 (18+39*↑(t%11)) 9 (shield (t%11))

set_option maxHeartbeats 2000000 in
theorem phases : ∀ t : Fin 11,
    Fixed 9 (18+39*↑t.val) (shield t.val) (shield ((t.val+1)%11)) := by
  decide +kernel

variable {x y : Row} {t : Nat}

theorem Wall.next (h : Wall x t) : Wall (step x) (t+1) := by
  have z := Band.next h (fixed (by decide : 0<9) (phases ⟨t%11,by omega⟩))
  dsimp only at z
  rw [show back false=0 from rfl,Int.sub_zero,Int.sub_zero,
    show (t%11+1)%11=(t+1)%11 by omega] at z
  exact z.phase (by omega)

theorem Wall.forever (h : Wall x t) (n : Nat) : Wall (run x n) (t+n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.next

theorem Wall.edit (h : Wall x t) (e : ∀i≤14,y i=x i) : Wall y t := by
  refine ⟨fun i l => (e i (by omega)).trans (h.1 i l),?_⟩
  rw [segment (y:=x) _ _ (fun k _ b => e k (by omega))]
  exact h.2

theorem Wall.silent (h : Wall x t) (i : Int) (l : i≤0) (n : Nat) :
    ¬heard (slide x i) n := by
  intro e
  have z (k : Int) (u : k≤1) : run (slide x i) n k=run (slide x i) (n+11) k := by
    rw [slideRun,slideRun,slide,slide,(h.forever _).1 _ (by omega),
      (h.forever _).1 _ (by omega)]
    exact same (by omega)
  exact e (Prod.ext (z 0 (by decide)) (z 1 (by decide)))

theorem Wall.plate (h : Wall x t) (d : t%11=0) (i : Int) (l : i<6) :
    x i=medium i := by
  rw [h.1 i l,d,medium]
  exact same (by omega)

theorem Wall.seam (h : Wall x t) (d : t%11=0) :
    ¬∀i,6≤i → i≤14 → x i=medium i := by
  intro e
  have v := h.2
  rw [d,segment (y:=medium) _ _ (fun k u z => e k u (by omega))] at v
  exact (by decide +kernel : (shield 0).testBit (word medium 6 9)≠true) v

end Rule30.Copper.GuardShadow
