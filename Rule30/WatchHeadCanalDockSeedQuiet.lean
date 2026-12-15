import Rule30.WatchHeadCanalDockSeedBoard

/-! A second fixed observation site on the same seed is quiet
forever. It lies 64 cells inside the terminal west wall. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Seed
open Fast (Top)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false

theorem prior {x : Row} {z k : Nat} (a : Top x (-↑k) z) (q : scan k z=true)
    (t : Nat) (h : t<k) : ¬detector.fires (run x t) := by
  have p := (a.run t).higher (k-t)
  have g : Top (run x t) 0 (Ray.walk z t >>> (k-t)) := by
    intro j
    have f := p j
    rw [frame,show -↑k+↑(k-t:Nat)+↑j+↑t=(0:Int)+↑j by omega] at f
    exact f
  exact fun e => scanned q _ h (bits g e)

private theorem shadow : ∀ p : Fin 13,
    ¬∀ i : Fin 15, ground p.val (64-i.val)=(1494:Nat).testBit i.val := by decide +kernel

theorem outside {x : Row} {t : Nat} (g : Lower x 0 t) : ¬detector.fires (slide x (-64)) := by
  intro e
  apply shadow ⟨t%13,by omega⟩
  intro i
  have h := (matchesAt _).mp e i
  rw [slide,show (0:Int)+↑i.val+ -64=0-↑(64-i.val:Nat) by omega,g] at h
  simpa only [ground,field,Nat.mod_mod] using h

private theorem early : scan 6415 seed=true := by decide +kernel

theorem dark (t : Nat) : ¬detector.fires (slide (run initial t) (-64)) := by
  by_cases h : t<6415
  · rw [←shifted]
    have q : Top (slide initial (-64)) (-↑(6415:Nat)) seed := by
      intro i
      rw [slide,show (-↑(6415:Nat):Int)+↑i+ -64= -6479+↑i by omega,top]
    exact prior q early t h
  have v : Locked (run deck.source (t-6415)) 0 (4+(t-6415)) := by
    generalize t-6415=k
    induction k with
    | zero => exact deck.lock
    | succ k ih => exact ih.step.2
  rw [show t=6415+(t-6415) by omega,run_add,terminal]
  exact outside v.1

theorem quiet {w : List Bool} (a : displacement w=0 ∨ displacement w= -64) (t : Nat) :
    ¬detector.fires (run (board w) t) := by
  rw [forward]
  rcases a with h|h
  · rw [h,show ∀ x, slide x 0=x by intro x;funext i;rw [slide,Int.add_zero]]
    exact deck.quiet _ _
  rw [h]
  exact dark _

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Seed
