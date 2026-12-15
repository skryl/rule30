import Rule30.ForwardLoomDrumTrack
import Rule30.ForwardLoomDrumNote

/-! Cold stock below the script is preserved until the actual front
arrives. The terminal record count is the absolute position of that
front in units of 306 sites. -/
namespace Rule30.ForwardLoom.Drum
open Weave HiddenTile
open Ruler (frame)

structure Mounted (x : Row) (a b : Bool) (w : List Bool) : Prop where
  high : Jack x (edge w.length) a b
  tape : Cold x (edge w.length) 13 (track w)
  low : Low x (gate w.length) (13+offset (track w))

variable {x : Row} {a b : Bool} {w : List Bool}

theorem Mounted.downstream (h : Mounted x a b w) {t : Nat}
    (f : ∀ r, r≤t → Strip (frame x r) (edge w.length) 2 (pair (13+r))) :
    Strip (frame x t) (gate w.length) 2 (pair (13+offset (track w)+t)) := by
  have g := (h.tape.wait (t:=t) fun r hr => f r (by omega)).last (f t (by omega))
  rw [(geometry b w).1,show 13+t+offset (track w)=13+offset (track w)+t by omega] at g
  exact g

theorem Mounted.launch (h : Mounted x (!b) b w) :
    Hot (frame x (latency b)) (edge w.length) b (track w) :=
  ⟨(h.tape.wait (t:=latency b) fun _ hr => h.high.before hr).adjust (fire b).1,h.high.release⟩

theorem Mounted.before (h : Mounted x (!b) b w) {t : Nat} (v : t<stage b w) :
    Strip (frame x t) (gate w.length) 2 (pair (13+offset (track w)+t)) := by
  by_cases e : t<latency b
  · exact h.downstream fun r hr => h.high.before (by omega)
  have := (table b w).2.2.2
  have z := h.launch.idle (t:=t-latency b) (by omega)
  have l := (fire b).1
  rw [←Ruler.add,show latency b+(t-latency b)=t by omega,(geometry b w).1,pair,
    show (phase b+offset (track w)+(t-latency b))%34=(13+offset (track w)+t)%34 by omega] at z
  exact z

theorem Mounted.fall (h : Mounted x (!b) b w) :
    Fall (frame x (stage b w)) (gate w.length) := by
  obtain ⟨u,v,q,r⟩ := table b w
  have z := h.launch.arrive
  rw [←Ruler.add,r,(geometry b w).1,q] at z
  have e := phase_time (track w) b
  rw [q,show phase false=2 by rfl] at e
  have := (fire b).1
  exact ⟨(h.low.wait fun t ht => h.before ht).adjust (by omega),z⟩

theorem stock_at (w : List Bool) (t : Nat) :
    stock (gate w.length) (13+offset (track w)+t)=stock 90 (92+t) := by
  have := (geometry false w).2.1
  unfold gate at *
  exact same_stock (by omega) (by omega)

theorem stock_after (w : List Bool) (b : Bool) (r : Nat) :
    stock (gate w.length) (2+r)=stock 90 (92+(stage b w+r)) := by
  have := (geometry b w).2.2.1
  unfold gate at *
  exact same_stock (by omega) (by omega)

theorem Mounted.unchanged (h : Mounted x a b w) {t : Nat}
    (u : a=b ∨ t≤stage b w) {i : Int} (l : i≤20) :
    run x t i=clock t i := by
  have f : Low (frame x t) (gate w.length) (13+offset (track w)+t) := by
    apply h.low.wait
    intro r hr
    by_cases e : a=b
    · subst a
      exact h.downstream fun n _ => h.high.equal n
    have tv := u.resolve_left e
    have z : a=(!b) := by cases a <;> cases b <;> simp_all
    subst a
    exact h.before (by omega)
  have v := f (i-↑t) (by unfold gate;omega)
  rw [stock_at,Ruler.frame,show i-↑t+↑t=i by omega] at v
  exact v

end Rule30.ForwardLoom.Drum
