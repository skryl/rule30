import Rule30.LampStopMeterOverflowPort

/-!
An intrinsic stationary overflow or high-bit indication from the first
increment. All eight literal register settings share the entire receiver.
Neither the firing predicate nor the register recurrence needs a schedule.
This receiver checks the first update only.
-/
namespace Rule30.Grid.Revisit.Visit.Three.Overflow
open PhaseCounter
open Ruler (frame)
open HiddenTile.Register (detector)
open HiddenTile.Fir (view)
open HiddenTile.Restart (Past)
set_option maxHeartbeats 18000000
set_option maxRecDepth 12000
set_option Elab.async false

def station : Int := 2108
def time (c : Choice) := 13690+c.ticks
def board (c : Choice) (k : Nat) := mount c station (Dock.terminal 30) k
def heard (x : Row) := ∃t,detector.fires (run x t)
def trial (c : Choice) (k : Nat) := edited (board c k) station true
def reading (c : Choice) (k t : Nat) :=
  if t<5 then detector.fires (run (board c k) t)
  else detector.fires (run (trial c k) (t-5))

theorem position : station=Dock.port 30 := by decide +kernel

theorem alarm (c : Choice) (k t : Nat) :
    detector.fires (run (board c k) t) ↔ t=time c ∧ c.bit k=c.accept := by
  have z := duration c
  have b := normal c station (Dock.terminal 30) k
  change run (board c k) c.ticks station=(c.bit k ^^ c.accept) ∧
    ∀i : Int,i<station → run (board c k) c.ticks i=Dock.terminal 30 i at b
  have h : ∀i : Int,i<Dock.port 30 →
      run (board c k) (30-(30-c.ticks)) i=Dock.terminal 30 i := by
    rw [←position,show 30-(30-c.ticks)=c.ticks by omega]
    exact b.2
  rw [Sentry.reached (x:=board c k) (d:=30) (k:=30-c.ticks) (by omega) h,
    show 30-(30-c.ticks)=c.ticks by omega,←position,b.1,show Dock.date 30=13720 by decide +kernel,
    show t+(30-c.ticks)=13720 ↔ t=time c by unfold time;omega]
  cases c.bit k <;> cases c.accept <;> simp

theorem highFlip (c : Choice) (k t : Nat) :
    detector.fires (run (trial c k) t) ↔ t+5=time c ∧ c.bit k≠c.accept := by
  have z := duration c
  have b := port c station (Dock.terminal 30) k true
  change run (trial c k) (c.ticks-5) station=(c.bit k ^^ true ^^ c.accept) ∧
    ∀i : Int,i<station → run (trial c k) (c.ticks-5) i=Dock.terminal 30 i at b
  have h : ∀i : Int,i<Dock.port 30 →
      run (trial c k) (30-(35-c.ticks)) i=Dock.terminal 30 i := by
    rw [←position,show 30-(35-c.ticks)=c.ticks-5 by omega]
    exact b.2
  rw [Sentry.reached (x:=trial c k) (d:=30) (k:=35-c.ticks) (by omega) h,
    show 30-(35-c.ticks)=c.ticks-5 by omega,←position,b.1,
    show Dock.date 30=13720 by decide +kernel,
    show t+(35-c.ticks)=13720 ↔ t+5=time c by unfold time;omega]
  cases c.bit k <;> cases c.accept <;> simp

theorem diagnostic (c : Choice) (k t : Nat) :
    reading c k t ↔ t=time c ∧ c.bit k≠c.accept := by
  unfold reading
  split
  · rw [alarm]
    exact iff_of_false (fun e => by unfold time at e;omega) (fun e => by unfold time at e;omega)
  rw [highFlip,Nat.sub_add_cancel (by omega)]

theorem intrinsic (c : Choice) (k : Nat) :
    heard (board c k) ↔ c.bit k=c.accept := by simp [heard,alarm]

theorem overflow (k : Nat) :
    heard (board ⟨.wrap,true⟩ k) ↔ k%8=7 := by simp [intrinsic,Choice.bit]

theorem high (k : Nat) :
    heard (board ⟨.high,true⟩ k) ↔ (k+1).testBit 2=true := by simp [intrinsic,Choice.bit]

theorem natural (c : Choice) (k : Nat) :
    let x := axis (board c k) station
    Runs x k ∧ (∀t,fires (frame x t) ↔ t%98304=0) ∧
      (heard (board c k) ↔ c.bit k=c.accept) := by
  have z := (installed c station (Dock.terminal 30) k).aligned
  exact ⟨z.runs,z.exact,intrinsic c k⟩

theorem causal (c : Choice) (k : Nat) :
    let z := HiddenTile.Fir.view (trial c k) (station+43)
    Shows z (result k true) ∧ Runs (frame z 98299) (result k true) ∧
      ((∃t,reading c k t) ↔ ¬heard (board c k)) := by
  obtain ⟨u,v,_⟩ := retained c station (Dock.terminal 30) k true
  exact ⟨u,v,by simp [diagnostic,intrinsic]⟩

theorem west (c : Choice) (k : Nat) : Past (board c k) (-55078) := by
  have a : Past (Dock.terminal 30) (-54958) := by
    have g : Past (Dock.terminal 30) (HiddenTile.Restart.base
        (HiddenTile.Turn.extent (Dock.size 30) 78)) := HiddenTile.Turn.west _ [Dock.invert]
    exact g
  have z := duration c
  intro i l
  rw [board,mount,if_pos (by unfold station;omega)]
  exact a.underneath (j:=station) (by decide) c.pilot c.ticks i (by omega)

theorem east (c : Choice) (k : Nat) (i : Int) (l : station+38<i) :
    board c k (i+20)=board c k i := by
  rw [board,mount,mount,if_neg (by omega),if_pos (by omega),
    if_neg (by omega),if_pos l,wind,wind,phaseBit,phaseBit,
    show (i+20-(station+38)-1).toNat%20=(i-(station+38)-1).toNat%20 by omega]

end Rule30.Grid.Revisit.Visit.Three.Overflow
