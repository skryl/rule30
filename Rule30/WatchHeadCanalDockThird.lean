import Rule30.WatchHeadCanalDockWord

/-! Checks for the three-tap word. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Three
open Watched.Control.Motion.Vault (Ray.walk)
set_option maxRecDepth 50000
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 150000

private theorem link : Ray.walk Trace.start 28080=Trace.stop :=
  (walkAdd Trace.r0 (walkAdd Trace.r8192 (walkAdd Trace.r16384 Trace.r24576)))
private theorem merge {x y a b : Nat} (r : Nat) (p : check a b x=true)
    (h : Ray.walk x a=y) (e : a+b=r) (g : scan b y=true) : scan r x=true := by
  subst r
  exact checkAdd p h g

private theorem verify : scan 28080 Trace.start=true :=
  (merge 28080 Trace.c0 Trace.r0 (by decide) (merge 19888 Trace.c8192 Trace.r8192 (by decide) (merge 11696 Trace.c16384 Trace.r16384 (by decide) (merge 3504 Trace.c24576 Trace.r24576 (by decide) (show scan 0 Trace.stop=true from rfl)))))
private theorem repeatAt : Ray.walk Trace.start 131072=Trace.start ^^^ 1 :=
  (walkAdd Trace.r0 (walkAdd Trace.r8192 (walkAdd Trace.r16384 (walkAdd Trace.r24576 (walkAdd Trace.r28080 (walkAdd Trace.r32768 (walkAdd Trace.r40960 (walkAdd Trace.r49152 (walkAdd Trace.r57344 (walkAdd Trace.r65536 (walkAdd Trace.r73728 (walkAdd Trace.r81920 (walkAdd Trace.r90112 (walkAdd Trace.r98304 (walkAdd Trace.r106496 (walkAdd Trace.r114688 Trace.r122880))))))))))))))))

def deck : Deck where
  gap := 28080
  start := Trace.start
  stop := Trace.stop
  bound := by decide +kernel
  walk := link
  safe := by decide +kernel
  head := by decide +kernel
  clear := verify

theorem first : Slot deck 0 4 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem second : Slot deck 432 10 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
private theorem terminal {s : Deck} {d j k x y : Nat}
    (l : d≤s.gap) (p : s.slice d=x) (q : 2*2^j=k)
    (g : Ray.walk x k=x ^^^ 1) (h : Ray.walk x d=y) (w : y%2^15=1495) : Slot s d j := by
  exact ⟨l,by rw [p,q,g],by rw [p,h,w]⟩

theorem third : Slot deck 28080 16 :=
  terminal (d:=28080) (j:=16) (s:=deck) (x:=Trace.start) (k:=131072) (y:=Trace.stop)
    (by decide +kernel) (by decide +kernel) (by decide) repeatAt link (by decide +kernel)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Three
