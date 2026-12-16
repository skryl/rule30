import Rule30.DoubleRelayReelStationTrigger

/-!
A site intervention at the delayed 111 visit silences both detectors.
This includes temporal words starting before the actual intervention.
-/
namespace Rule30.DoubleRelay.Reel.Station
open HiddenTile.Holly.Home
open Feed (Digit)
set_option Elab.async false

/-- Observe `x` strictly before `e` and `y` starting at `e`. -/
def trial (x y : Row) (e t : Nat) : Row := if t<e then run x t else run y (t-e)

def observed (z : Nat → Row) (t : Nat) : Prop :=
  ∀ u,u<4096 → z (t+u) sensor=Nine.beat 0 u

variable {x y : Row} {b n e : Nat}

theorem crossing (early : ∀t,t<e → ¬watch x t) (late : ∀t,¬watch y t)
    (same : ∀u,u<b+10 → run y u sensor=run x (e+u) sensor)
    (blank : ∀u : Fin 10,run y (b+u.val) sensor=false) (t : Nat) :
    ¬observed (trial x y e) t := by
  intro g
  by_cases z : t<e
  · by_cases w : t+4096≤e+b+10
    · apply early t z
      intro u l
      have a := g u l
      rw [trial] at a
      split at a
      · exact a
      · rw [same _ (by omega),show e+(t+u-e)=t+u by omega] at a
        exact a
    · let v := e+b-t
      obtain ⟨u,h⟩ := Nine.high v
      rw [←g _ (by unfold v;omega),trial,if_neg (by unfold v;omega),
        show t+(v+u.val)-e=b+u.val by unfold v;omega,blank] at h
      contradiction
  · apply late (t-e)
    intro u l
    have a := g u l
    rw [trial,if_neg (by omega),show t+u-e=t-e+u by omega] at a
    exact a

theorem linked (west : ∀i,i<0 → y i=run x e i) (u : Nat) (h : u<851) :
    run y u sensor=run x (e+u) sensor := by
  rw [run_add]
  apply light_cone
  intro i _ l
  exact west i (by unfold sensor at l;omega)

def intervene (x : Row) (n : Nat) (j : Digit) :=
  trial x (j.edit (run x (delay n))) (delay n)

theorem suppression (h : Live x (arm n) 0 idle false) (j : Digit) (t : Nat) :
    ¬lamp.fires (intervene x n j t) ∧ ¬observed (intervene x n j) t := by
  constructor
  · rw [intervene,trial]
    split
    · exact fun e => (firstAlarm h).2 t (by omega) ((h.equivalent t).mp e)
    · exact (silent h j _).1
  · apply crossing (b:=658) (fun u l => (firstAlarm h).2 u (by omega))
      (fun u => (silent h j u).2) _ ((generated h).edit j).ready.blank
    intro u l
    apply linked _ u (by omega)
    intro i z
    have p : i≠j.site := by
      have b : 0≤j.site := by cases j <;> decide
      omega
    exact Classical.byContradiction (fun a => p ((j.only _ i).mp a))

end Rule30.DoubleRelay.Reel.Station
