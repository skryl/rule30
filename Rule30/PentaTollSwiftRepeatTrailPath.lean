import Rule30.PentaTollSwiftRepeatTrailPower
import Rule30.PentaTollSwiftRepeatTrailFront

/-! One time-only position at every tick. Its period is 69,537
ticks for every sequence of cards, even for nonperiodic programs.
The only exceptional low is the raw alarm 326 ticks after launch. -/
namespace Rule30.Penta.Toll.Swift.Trail
open Rule30.HiddenTile.Holly.Home (period)
set_option Elab.async false
set_option maxHeartbeats 4000000

def guard (r : Nat) : Int :=
  if r<247 then bridge (247-r)
  else if r<10088 then ticking (r-247)
  else if r<11235 then approach (11235-r)
  else if r<68914 then cruising (r-11235)
  else bridge (69784-r)

def path (t : Nat) : Int :=
  let r := t%69537
  if r=11561 then -5590 else guard r

theorem repeatsPath (t : Nat) : path (t+69537)=path t := by
  simp only [path,Nat.add_mod_right]

variable {x : Row} {v : Nat → Rule30.Two.Feedback.Five.State}

theorem powered (h : Eye.Watch x v) (g : Clocks x) (t : Nat) :
    -18000≤guard (t%69537) ∧ guard (t%69537)<0 ∧ run x t (guard (t%69537))=true := by
  let k := t/69537
  let r := t%69537
  have e : t=69537*k+r := by unfold k r;omega
  have l : r<69537 := by unfold r;omega
  change -18000≤guard r ∧ guard r<0 ∧ run x t (guard r)=true
  unfold guard
  split
  · obtain ⟨a,b,c⟩ := bridgeHigh g k t (247-r) (by omega) (by unfold period;omega)
    exact ⟨by omega,b,c⟩
  split
  · obtain ⟨a,b,c⟩ := tickingHigh g k (r-247) (by omega)
    rw [show period*k+(247+(r-247))=t by unfold period;omega] at c
    exact ⟨by omega,b,c⟩
  split
  · have s := approachHigh h k (11235-r) (by omega)
    rw [show anchor k-(11235-r)=t by unfold anchor period;omega] at s
    exact s
  split
  · obtain ⟨a,b,c⟩ := cruisingHigh h k (r-11235) (by omega)
    rw [show anchor k+(r-11235)=t by unfold anchor period;omega] at c
    exact ⟨by omega,b,c⟩
  obtain ⟨a,b,c⟩ := bridgeHigh g (k+1) t (69784-r) (by omega) (by unfold period;omega)
  exact ⟨by omega,b,c⟩

theorem bounded (t : Nat) : -18000≤path t ∧ path t<0 := by
  have b := powered (Hold.Boot.Short.watchArmed []) (real []) t
  simp only [path]
  split <;> omega

theorem reports (h : Eye.Watch x v) (g : Clocks x) (t : Nat) :
    run x t (path t)=false ↔ ∃u,t=u+326 ∧ plate.fires (run x u) := by
  constructor
  · intro e
    simp only [path] at e
    split at e
    · rename_i r
      let k := t/69537
      have eq : t=Port.base k+396 := by unfold k Port.base period;omega
      rw [eq,(Guard.trace h).level] at e
      refine ⟨anchor k,by unfold Port.base anchor at *;omega,(h.spatial _).mpr ⟨k,rfl,?_⟩⟩
      simpa using e
    rw [(powered h g t).2.2] at e
    exact Bool.noConfusion e
  · rintro ⟨u,rfl,d⟩
    obtain ⟨k,rfl,b⟩ := (h.spatial u).mp d
    simp only [path]
    rw [if_pos (by unfold anchor period;omega),
      show anchor k+326=Port.base k+396 by unfold Port.base anchor;omega,
      (Guard.trace h).level,b]
    decide

theorem allCards {p : Hold.Program} {s : Hold.Boot.Menu} (h : Hold.Boot.Fits x p s) (t : Nat) :
    run x t (path t)=false ↔ ∃u,t=u+326 ∧ plate.fires (run x u) :=
  reports h.watch (slots h) t

open Hold.Boot.Short
theorem armedReport (w : List Hold.Literal.Token) (t : Nat) :
    run (armed w) t (path t)=false ↔ ∃u,t=u+326 ∧ plate.fires (run (armed w) u) :=
  reports (watchArmed w) (real w) t

open DoubleRelay.Bobbin in
theorem computer (p : Two.CM.Table) (σ : Two.CM.State)
    (h : Match (Hold.encode p σ) (armed (Hold.encode p σ))) :
    let x := Hold.Boot.setup.row (patch (Hold.encode p σ))
    ((∃t,run x t (path t)=false) ↔ Two.CM.Terminates p σ) ∧
    ((∀a,∃t,a≤t ∧ run x t (path t)=false) ↔ Two.CM.Terminates p σ) := by
  let w := Hold.encode p σ
  have b (t : Nat) : run (armed w) t (path t)=false ↔ run (armed w) t (watchPath t)=false :=
    (armedReport w t).trans (pathFires w t).symm
  change ((∃t,run (armed w) t (path t)=false) ↔ _) ∧
    ((∀a,∃t,a≤t ∧ run (armed w) t (path t)=false) ↔ _)
  simp only [b]
  exact Hold.Boot.Short.oneBit p σ h

end Rule30.Penta.Toll.Swift.Trail
