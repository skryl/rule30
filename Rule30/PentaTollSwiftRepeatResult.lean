import Rule30.PentaTollSwiftRepeatStation
import Rule30.PentaTollSwiftRepeatFlow

/-! The fixed stationary plate, checked every tick, on a film with
one external assignment site. A finite patch sets the entire input.
The uniform three-slot hold is supplied, not a FIFO assumption. -/
namespace Rule30.Penta.Toll.Swift.Nine.Repeat
open Port (play flow lamps listen)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def encode (p : Two.CM.Table) (σ : Two.CM.State) := Triad.beginAt (Triad.instanceFor p σ)
def initial (p : Two.CM.Table) (σ : Two.CM.State) := fixed.seedBit (encode p σ)
def payload (p : Two.CM.Table) (σ : Two.CM.State) :=
  Port.patch (initial p σ) (2*(fixed.period*(encode p σ).length))

def installation := stock Port.zeros

/-- This fixed function of the initial row takes no CM2 parameter. -/
def station (x : Row) := play cards fixed.period fixed.pos x (Port.sample x)
def screen (x : Row) := Port.film cards fixed.period (Port.sample x) (station x)

variable (p : Two.CM.Table) (σ : Two.CM.State)

def board := installation.row (payload p σ)
def stream := station (board p σ)

theorem patchSize : (payload p σ).length=12*(fixed.period*(encode p σ).length) := by
  rw [payload,Port.size]
  omega

theorem seedLow : initial p σ 0=false := by
  apply Bool.eq_false_iff.mpr
  rw [ne_eq,initial,fixed.seedBit_iff]
  rintro ⟨i,h,e⟩
  have := (fixed.rootRange (encode p σ)[i]).1
  omega

theorem initialized : Port.sample (board p σ)=initial p σ := by
  refine Port.loaded cards fixed.period _ _ (seedLow p σ) ?_
  intro i l
  apply Bool.eq_false_iff.mpr
  rw [ne_eq,initial,fixed.seedBit_iff]
  intro a
  have := a.bounds
  omega

theorem running : Port.Runs cards fixed.period (initial p σ) (stream p σ) := by
  rw [←initialized]
  exact Port.actual fixed.pos (periodic.ready Port.zeros (payload p σ)) _

theorem invited : listen cards (initial p σ) fixed.period (stream p σ)=
    fixed.filter (Port.raw (initial p σ) fixed.period (stream p σ)) := by
  funext j
  cases j with
  | zero =>
    simp [listen,Code.filter,Port.raw,Code.hold,seedLow,fixed.pos]
  | succ j => rfl

theorem queue :
    (flow (unit (Triad.instanceFor p σ)) fixed.period (initial p σ) (stream p σ)).Ordered := by
  let f := stream p σ
  let v := initial p σ
  have a : ∀k,lamps f k=true → listen cards v fixed.period f (k/3)=true :=
    (running p σ).active
  have e : fixed.Echo (encode p σ) (Port.raw v fixed.period f) (lamps f) := fun _ _ => rfl
  intro k
  change ∃m,Eye.record fixed.address (listen cards (initial p σ) fixed.period (stream p σ)) 0 m=
    encode p σ++Eye.record fixed.target (lamps (stream p σ)) 0 k
  have b : listen cards v fixed.period f=fixed.filter (Port.raw v fixed.period f) := invited p σ
  rw [b] at a
  rw [invited]
  exact ⟨_,(e.line a).fifo a k⟩

theorem universal :
    (∃t,plate.fires (screen (board p σ) t)) ↔ Two.CM.Terminates p σ := by
  unfold screen
  rw [initialized]
  exact (Port.trace (u:=unit (Triad.instanceFor p σ)) (running p σ) (queue p σ)).trans (Triad.universal p σ)

theorem recurrent :
    (∀n,∃t,n≤t ∧ plate.fires (screen (board p σ) t)) ↔ Two.CM.Terminates p σ := by
  unfold screen
  rw [initialized]
  exact (Port.repeated (u:=unit (Triad.instanceFor p σ)) (running p σ) (queue p σ)).trans (Triad.universal p σ)

end Rule30.Penta.Toll.Swift.Nine.Repeat
