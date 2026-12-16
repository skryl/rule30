import Rule30.MovingReelCarrier

/-! Arrival of the distant bit controls one NAND operation, then
leaves the sensor permanently high. Every observation is at a
fixed position and all finite approach distances use the same word. -/
namespace Rule30.MovingReel
open HiddenTile.Holly.Home
open Routing.Op (LeftEq)

def decoder := plate openStep endTape
def markTime (m : Nat) := receiveTime m+1103
def wallTime (m : Nat) := receiveTime m+period

variable {x : Row} {s : Register} {a : Bool} {m t : Nat}

theorem Wired.ready (g : Wired x decoder m a s) :
    Prepared (run x (receiveTime m)) endTape (nandPins a s.answer) openStep :=
  ⟨g.receive.1,g.receive.2⟩

theorem Wired.nand (g : Wired x decoder m a s) :
    run x (receiveTime m) 0=s.answer ∧ run x (receiveTime m) 1=false ∧
    run x (receiveTime m) 2=(!a) ∧ run x (receiveTime m+14) (-6)=(!(a && s.answer)) := by
  obtain ⟨p,q,r⟩ := Register.cells g.ready.data
  rw [run_add,g.ready.result.1,nandPins.answer]
  exact ⟨p,q,r,rfl⟩

theorem nandPins.active (a v : Bool) :
    ((nandPins a v).advance openStep).a=(a && v) := by decide +revert +kernel

theorem Wired.mark (g : Wired x decoder m a s) (e : (a && s.answer)=true) :
    lamp.fires (run x (markTime m)) := by
  rw [markTime,run_add]
  exact g.ready.emitted ((nandPins.active _ _).trans e)

theorem Wired.finalRow (g : Wired x decoder m a s) : LeftEq (run x (wallTime m)) endTape := by
  rw [wallTime,run_add]
  exact g.ready.returns.1

theorem Wired.last (g : Wired x decoder m a s) (e : watch x t) : t+4095<wallTime m := by
  have w := e 4095 (by decide)
  apply Decidable.byContradiction
  intro b
  obtain ⟨r,j⟩ := Nat.exists_eq_add_of_le (show wallTime m≤t+4095 by omega)
  rw [j,run_add,endTape.fixed g.finalRow,show Nine.beat 0 4095=false by decide] at w
  contradiction

theorem Wired.first (g : Wired x decoder m a s) (e : watch x t) : markTime m≤t+486 := by
  by_cases b : t+1000≤receiveTime m
  · have q := g.repeats t b
    rw [e _ (by decide),e _ (by decide),show Nine.beat 0 11=true by decide,
      show Nine.beat 0 19=false by decide] at q
    contradiction
  apply Decidable.byContradiction
  intro z
  let v := receiveTime m+851-t
  obtain ⟨u,h⟩ := Nine.high v
  unfold markTime at z
  rw [←e _ (by unfold v;omega),show t+(v+u.val)=receiveTime m+(851+u.val) by unfold v;omega,
    run_add,g.ready.blank] at h
  contradiction

theorem Wired.matchTime (g : Wired x decoder m a s) (e : watch x t) :
    t=markTime m ∧ (a && s.answer)=true := by
  let u := t+486-markTime m
  have b := g.first e
  have l := g.last e
  have w := e 486 (by decide)
  have z := e 587 (by decide)
  have c : u+101≤10526 := by unfold u markTime wallTime period at *;omega
  rw [show Nine.beat 0 486=false by decide,
    show t+486=receiveTime m+(1103+u) by unfold u markTime at *;omega,
    run_add,g.ready.hears _ (by omega)] at w
  rw [show Nine.beat 0 587=true by decide,
    show t+587=receiveTime m+(1103+(u+101)) by unfold u markTime at *;omega,
    run_add,g.ready.hears _ c] at z
  obtain ⟨q,p⟩ := watch.drop w z
  exact ⟨by unfold u at p;omega,(nandPins.active a s.answer).symm.trans ((departure.zero _).mp q)⟩

theorem Wired.vertical (g : Wired x decoder m a s) (t : Nat) :
    watch x t ↔ t=markTime m ∧ (a && s.answer)=true := by
  constructor
  · exact g.matchTime
  rintro ⟨rfl,h⟩
  exact lamp.confirmed (g.mark h)

theorem Wired.spatial (g : Wired x decoder m a s) (t : Nat) :
    lamp.fires (run x t) ↔ t=markTime m ∧ (a && s.answer)=true := by
  constructor
  · exact fun h => g.matchTime (lamp.confirmed h)
  rintro ⟨rfl,h⟩
  exact g.mark h

end Rule30.MovingReel
