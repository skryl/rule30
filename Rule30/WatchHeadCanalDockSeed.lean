import Rule30.WatchHeadCanalDockSeedWord

/-! A single finite strip. Its negative history closes at a
Canal station. All remaining checks use the same strip. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Seed
open Watched.Control.Motion.Vault (Ray.walk)
open Ruler (frame)
set_option maxHeartbeats 4000000
set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 30000

theorem terminal : run initial 6415=deck.source := deck.restored 80

private theorem ground64 : ∀ i : Fin 64,
    low.testBit i.val=ground 4 (64-i.val) := by decide +kernel

private theorem recover {x : Row} {z k : Nat} {a : Int} {s : Deck}
    (h : Edge.Finite x) (p : run x k=s.source) (v : a+↑k= -64)
    (q : Ray.walk z k=2^64*s.stop+low) : Fast.Top x a z := by
  apply Edge.recoverTop (t:=k) h
  intro i
  rw [frame,p,q,Nat.testBit_two_pow_mul_add _ (by decide +kernel)]
  split
  · rename_i l
    rw [show a+↑i+↑k=0-↑(64-i:Nat) by omega,s.lock.1]
    exact (ground64 ⟨i,l⟩).symm
  rw [show a+↑i+↑k=0+↑(i-64:Nat) by omega,s.top]

theorem top : Fast.Top initial (-6479) seed :=
  recover (x:=initial) (s:=deck) (deck.finite 80) terminal (by decide) (by decide +kernel)

theorem high : Fast.Top initial (-80) 1489 := by
  have h := top.higher 6399
  have p : seed>>>6399=1489 := by decide +kernel
  rw [p] at h
  exact h

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Seed
