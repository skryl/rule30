import Rule30.WatchHeadCanalForkVeto

/-! During 10 the first visit to phase one reads zero. Separate
changes to that zero, to the newly written 1 at the same tick,
or to the 1 on consumption all destroy the later high bit, the
marked parse and every future report. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Fork
open Fast (Clock Top)
open Watched.Control.Motion.Vault (Ray.walk)

def Tested (c : Clock) (r t d : Nat) (b : Bool) :=
  let p := c.tap r+↑t
  t+d=7090 ∧ run c.x t p=b ∧ cut c r t p=(!b) ∧
  viewed c r t d (c.tap 10)=false ∧
  ¬c.Mark 2 1 (viewed c r t d) ∧ ¬Watched.alarm.eventually (cut c r t)

def shifted (t j d : Nat) := Ray.walk (Ray.walk seed t ^^^ 2^j) d

variable (n : Nat)

private theorem high {t j d r : Nat}
    (a : (sender n true false).tap r=root n+↑j) :
    Top (viewed (sender n true false) r t d) (root n) (shifted t j d) := by
  have h : Top (board n true false) (root n) seed := by
    have q := exposed n true false
    rw [show raw true false=seed by decide +kernel] at q
    exact q
  have p := switch (advance h t) j
  rw [show root n+↑t+↑j=root n+↑j+↑t by omega,←a] at p
  have y : Top (cut (sender n true false) r t) (root n+↑t)
      (Ray.walk seed t ^^^ 2^j) := p
  intro i
  rw [viewed,show root n+↑i+↑(t+d:Nat)=root n+↑t+↑d+↑i by omega]
  exact advance y d i

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false

private theorem unscheduled :
    ∀ u : Fin 32, ¬∀ i : Fin 11,
      (shifted 770 17 6320).testBit (15+i.val)=
      (Ray.walk seed (2*u.val)).testBit (15+i.val) := by decide +kernel

theorem missDamaged :
    let c := sender n true false
    ¬c.Mark 2 1 (viewed c 4 770 6320) := by
  intro c
  have pin : c.tap 5=root n+14 := by
    have h : Top c.x (root n) (raw true false) := exposed n true false
    exact c.locate (h.higher 14) 5 (by rw [show c.P=2 from rfl];decide +kernel)
  have v : Top (viewed c 4 770 6320) (root n) (shifted 770 17 6320) :=
    high n (address n true false).2
  rintro ⟨j,w,_,p⟩
  let m := c.offset (launch j (true::w)) (Fast.precision j (true::w))
  let u : Fin 32 := ⟨m%32,by omega⟩
  apply unscheduled u
  intro i
  let q := root n+↑(15+i.val:Nat)
  have d : q≤c.d := by rw [show c.d=root n+25 from rfl];unfold q;omega
  have t : c.tap 5<q := by rw [pin];unfold q;omega
  have z := c.decreasing (j:=5) (k:=Fast.precision j (true::w)) (by simp [Fast.precision];omega)
  have a : viewed c 4 770 6320 q=c.row m q := (c.band ..).mp p _ (Int.lt_trans z t) d
  have b := (c.band ..).mp ((c.residue m u.val 5).mpr
    (show m%32=u.val%32 from (Nat.mod_mod m 32).symm)) q t d
  have f : c.row u.val q=(Ray.walk seed (2*u.val)).testBit (15+i.val) := by
    have h := readAt n true false (15+i.val) u.val
    rw [show raw true false=seed by decide +kernel] at h
    exact h
  exact ((v _).symm.trans a).trans (b.trans f)

private theorem parentDamaged {t d : Nat} (q : t+d=7090) :
    let c := sender n true false
    ¬c.Mark 2 1 (viewed c 7 t d) := by
  intro c
  exact Lane.lost (c:=c) (n:=3545) (r:=7) (by rw [show c.E=39 from rfl])
    (by decide) (contrast (by rw [show c.P=2 from rfl];omega))

private theorem verify {t j d r : Nat} (b : Bool) (e : t+d=7090)
    (a : (sender n true false).tap r=root n+↑j)
    (u : (Ray.walk (raw true false) t).testBit j=b)
    (z : (shifted t j d).testBit 0=false)
    (p : ¬(sender n true false).Mark 2 1 (viewed (sender n true false) r t d))
    (h : ¬Watched.alarm.eventually (cut (sender n true false) r t)) :
    Tested (sender n true false) r t d b := by
  let c := sender n true false
  have val : run c.x t (c.tap r+↑t)=b := by
    rw [show c.tap r=root n+↑j from a]
    exact ((exposed n true false).run t j).trans u
  refine ⟨e,val,(flipValue c r _).trans (by rw [val]),?_,p,h⟩
  have k := high n (t:=t) (d:=d) a 0
  rw [Int.natCast_zero,Int.add_zero] at k
  rw [(later n).2,k,z]

theorem onMiss : Tested (sender n true false) 4 770 6320 false := by
  refine verify n (j:=17) false (by decide) (address n true false).2 (by decide +kernel)
    (by decide +kernel) (missDamaged n) ?_
  rw [cutFour]
  exact miss n

theorem onBirth : Tested (sender n true false) 7 770 6320 true := by
  refine verify n (j:=7) true (by decide) (later n).1 (by decide +kernel)
    (by decide +kernel) (parentDamaged n (by decide)) ?_
  rw [cutSeven]
  exact birth n

theorem onRead : Tested (sender n true false) 7 818 6272 true := by
  refine verify n (j:=7) true (by decide) (later n).1 (by decide +kernel)
    (by decide +kernel) (parentDamaged n (by decide)) ?_
  rw [cutSeven]
  exact parent n

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Fork
