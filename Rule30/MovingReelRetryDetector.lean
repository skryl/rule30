import Rule30.MovingReelRetryLoop

/-! No observer picks a sampling window. All candidate starts,
including those before the first packet, obey the same test. -/
namespace Rule30.MovingReel
namespace Retry
open HiddenTile HiddenTile.Holly.Home

def moment (u k : Nat) := u+speed*k+1103
def accepted (u : Nat) (i : Retry) (t : Nat) := ∃k,t=moment u k ∧ phase i k=.ready

variable {x : Row} {i : Retry} {t k u : Nat}

theorem Operating.listen (h : Operating x u i) (k v : Nat) (l : v≤10598) :
    run x (moment u k+v) (-948)=Nine.beat
      (departure (Retry.table (phase i k).readout.tally)) v := by
  rw [moment,Nat.add_assoc,run_add]
  exact (h.each k).trip.hears v l

theorem Operating.match (h : Operating x u i) (g : watch x t)
    (a : moment u k≤t+486) (l : t+587≤moment u k+10598) :
    t=moment u k ∧ phase i k=.ready := by
  let v := t+486-moment u k
  have r := g 486 (by decide)
  have b := g 587 (by decide)
  rw [show Nine.beat 0 486=false by decide,show t+486=moment u k+v by unfold v;omega,
    h.listen _ _ (by unfold v;omega)] at r
  rw [show Nine.beat 0 587=true by decide,show t+587=moment u k+(v+101) by unfold v;omega,
    h.listen _ _ (by unfold v;omega)] at b
  obtain ⟨q,e⟩ := watch.drop r b
  exact ⟨by unfold v at e;omega,(Retry.active _).mp ((departure.zero _).mp q)⟩

theorem Operating.reject (h : Operating x u i) (g : watch x t)
    (a : t+486<moment u k) (l : moment u k≤t+4096) : False := by
  let v := u+speed*k+851-t
  obtain ⟨j,b⟩ := Nine.high v
  unfold moment at a l
  rw [←g _ (by unfold v;omega),
    show t+(v+j.val)=u+speed*k+(851+j.val) by unfold v;omega,run_add,(h.each k).trip.blank] at b
  contradiction

theorem Operating.recognize (h : Operating x u i) (w : u≤41) (g : watch x t) : accepted u i t := by
  have a : u+1103≤t+486 := by
    apply Decidable.byContradiction
    intro c
    exact h.reject g (k:=0) (by unfold moment;omega) (by unfold moment;omega)
  let k := (t+486-(u+1103))/speed
  have z : moment u k≤t+486 ∧ t+486<moment u (k+1) := by unfold k moment speed;omega
  have l : t+587≤moment u k+10598 := by
    apply Decidable.byContradiction
    intro c
    exact h.reject g z.2 (by unfold moment speed at *;omega)
  exact ⟨k,h.match g z.1 l⟩

theorem Operating.emit (h : Operating x u i) (a : accepted u i t) : lamp.fires (run x t) := by
  obtain ⟨k,rfl,w⟩ := a
  rw [moment,run_add]
  exact (h.each k).trip.emitted ((Retry.active _).mpr w)

theorem Operating.detect (h : Operating x u i) (w : u≤41) (t : Nat) :
    (lamp.fires (run x t) ↔ accepted u i t) ∧ (watch x t ↔ accepted u i t) :=
  ⟨⟨fun a => h.recognize w (lamp.confirmed a),h.emit⟩,
    ⟨h.recognize w,fun a => lamp.confirmed (h.emit a)⟩⟩

theorem Operating.silent (h : Operating x u .quiet) (w : u≤41) (t : Nat) :
    ¬lamp.fires (run x t) ∧ ¬watch x t := by
  have a : ¬accepted u .quiet t := by
    rintro ⟨k,_,e⟩
    rw [phase.quiet] at e
    contradiction
  rw [(h.detect w t).1,(h.detect w t).2]
  exact ⟨a,a⟩

end Retry
end Rule30.MovingReel
