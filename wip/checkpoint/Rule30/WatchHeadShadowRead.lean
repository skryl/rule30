import Rule30.WatchHeadShadowProbe

/-! Read the neighboring record immediately when the tap is low.
A high tap flips the record, then the first return to low uses the
changed value. A single-site diagnostic proves the dependence. -/
namespace Rule30.HeadShadow
open Packet Plan.Packed Ruler HeadChip HeadFork
open HeadLift (beat drive belt Rail Quiet)
open Quad.Glider.Courier (Below paste)

variable {x : Row} {r : Int}

def lag (q b : Bool) := if q then (if b then 1 else 2) else 0

def change (x : Row) (r : Int) (v : Bool) :=
  HeadGauge.substitute (frame x 1) r v

theorem pair (x : Row) (r : Int) :
    frame x 1 (r-1)=(x (r-1) ^^ (x r || x (r+1))) ∧
    frame x 1 (r-2)=(x (r-2) ^^ (x (r-1) || x r)) := by
  rw [HeadGauge.tick,HeadGauge.tick,
    show r-1+1=r by omega,show r-1+2=r+1 by omega,
    show r-2+1=r-1 by omega,show r-2+2=r by omega]
  exact ⟨rfl,rfl⟩

theorem Probe.write (h : Probe x r) :
    frame x 1 (r-1)=(x (r-1) ^^ x r) := by
  rw [(pair x r).1,h.1,Bool.or_false]

theorem Probe.enabled (h : Probe x r) (q : x r=true) :
    frame x 1 r=(!x (r+2)) ∧ frame x 1 (r-1)=(!x (r-1)) ∧
    frame x 1 (r-2)=(!x (r-2)) := by
  rw [h.write,(pair x r).2,HeadGauge.tick,q,h.1]
  simp

theorem second (h : x r=true) (a : x (r+1)=true) :
    frame x 1 r=false ∧ frame x 2 (r-2)=(x (r-2) ^^ x (r-1)) := by
  rw [show 2=1+1 by rfl,add,(pair (frame x 1) r).2,(pair x r).1,(pair x r).2,
    HeadGauge.tick,h,a]
  cases x (r-1) <;> cases x (r-2) <;> simp

theorem Probe.delay (h : Probe x r) :
    let d := lag (x r) (x (r+2))
    d≤2 ∧ (∀ t<d,frame x t r=true) ∧ frame x d r=false ∧
    frame x (d+1) (r-2)=(x (r-2) ^^ x (r-1)) := by
  cases q : x r with
  | false =>
    simp [lag,origin,q,(pair x r).2]
  | true =>
    obtain ⟨a,b,c⟩ := h.enabled q
    cases w : x (r+2) with
    | true =>
      rw [w] at a
      simp [lag,origin,q,a,(pair (frame x 1) r).2,b,c,
        show frame x 2=frame (frame x 1) 1 by rw [←add]]
    | false =>
      rw [w] at a
      have u := second a (h.2.resolve_left (by simp [w]))
      refine ⟨by decide,?_,?_,?_⟩
      · intro t l
        change t<2 at l
        rcases (show t=0 ∨ t=1 by omega) with e|e
        · rw [e,origin,q]
        rw [e,a];rfl
      · rw [←add] at u
        exact u.1
      have v := u.2
      rw [←add,b,c] at v
      rw [show lag true false+1=1+2 by rfl,v]
      cases x (r-1) <;> cases x (r-2) <;> rfl

theorem Probe.useChanged (h : Probe x r) (q : x r=true) (v : Bool) :
    frame (change x r v) (lag true (x (r+2))) (r-2)=((!x (r-2)) ^^ v) := by
  have a : change x r v r=(!x (r+2)) := by
    simpa [change,HeadGauge.substitute,show r≠r-1 by omega] using (h.enabled q).1
  have b : change x r v (r-1)=v := by simp [change,HeadGauge.substitute]
  have c : change x r v (r-2)=(!x (r-2)) := by
    simpa [change,HeadGauge.substitute,show r-2≠r-1 by omega] using (h.enabled q).2.2
  cases z : x (r+2) with
  | true =>
    rw [z] at a
    change frame _ 1 _=_
    rw [(pair _ r).2,c,b,a]
    simp
  | false =>
    rw [z] at a
    have e : change x r v (r+1)=true := by
      simpa [change,HeadGauge.substitute,show r+1≠r-1 by omega] using
        h.2.resolve_left (by simp [z])
    change frame _ 2 _=_
    rw [(second a e).2,c,b]

end Rule30.HeadShadow
