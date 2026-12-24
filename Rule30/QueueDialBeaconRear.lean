import Rule30.QueueDialBeaconWall

/-! At the start of each append release a new marker. Its chase
departs on the last reflection from the old wall. The new wall is
in place by the arrival of even an immediate next request. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Beacon
open Pulse (Word)
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 650000

def speed (b : Bool) := if b then fifths else half
def next (q : Wall) (t u : Nat) : Wall := ⟨8*q.dist,t+u+8*q.dist⟩

theorem grew (q : Wall) (t u : Nat) (b : Bool) (p : Wall)
    (h : u=q.width*(4+2*b.toNat)) :
    form (speed b) t u p ↔ p=next q t u := by
  unfold Wall.width at h
  cases b
  · rw [speed,if_neg Bool.false_ne_true,equal]
    have y : u=8*q.dist := by simp at h;omega
    rw [y];rfl
  have y : u=12*q.dist := by simp at h;omega
  rw [speed,if_pos rfl,y,slower];rfl

theorem distance (q : Wall) (t u : Nat) :
    (next q t u).width=Gauge.grow q.width := by
  rw [Gauge.growth]
  simp only [next,Wall.width];omega

theorem instant (q : Wall) (t u : Nat) : (next q t u).active (t+u) := Nat.le_refl _

def write (q : Wall) (t : Nat) : Word → Nat → Wall → Prop
  | [],d,p => d=0 ∧ p=q
  | b::v,d,p => ∃u k a,laps q t (4+2*b.toNat) u ∧ form (speed b) t u a ∧
      write a (t+u) v k p ∧ d=u+k

theorem active (q : Wall) (t : Nat) (v : Word) (d : Nat) (p : Wall)
    (g : q.active t) (h : write q t v d p) : p.active (t+d) := by
  induction v generalizing q t d with
  | nil =>
    obtain ⟨rfl,rfl⟩ := h
    exact g
  | cons b v ih =>
    obtain ⟨u,k,a,e,f,z,rfl⟩ := h
    have y := (measured _ _ _ _ g).mp e
    obtain rfl := (grew q t u b a y).mp f
    rw [←Nat.add_assoc]
    exact ih _ _ _ (instant ..) z

theorem written (q : Wall) (t : Nat) (v : Word) (d r : Nat) (g : q.active t) :
    (∃p,write q t v d p ∧ p.width=r) ↔ Gauge.push q.width v d r := by
  induction v generalizing q t d with
  | nil => simp [write,Gauge.push,and_assoc,eq_comm (a:=r)]
  | cons b v ih =>
    rw [Gauge.push]
    constructor
    · rintro ⟨p,⟨u,k,a,e,f,z,rfl⟩,y⟩
      have h := (measured _ _ _ _ g).mp e
      obtain rfl := (grew q t u b a h).mp f
      refine ⟨u,k,(Gauge.measured ..).mpr h,?_,rfl⟩
      rw [←distance q t u]
      exact (ih _ _ _ (instant ..)).mp ⟨p,z,y⟩
    rintro ⟨u,k,e,f,rfl⟩
    have h := (Gauge.measured ..).mp e
    rw [←distance q t u] at f
    obtain ⟨p,z,y⟩ := (ih _ _ _ (instant ..)).mpr f
    exact ⟨p,⟨u,k,_,(measured _ _ _ _ g).mpr h,(grew _ _ _ _ _ h).mpr rfl,z,rfl⟩,y⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Beacon
