import Rule30.TwoSixValveArchiveCross

/-!
The transfer and all subsequent copies use the same fixed
requests at every register size. At completion the actual
receiving cell equals the earlier Y signal. The registers have
the full arithmetic semantics, including arbitrary high digits.
-/
namespace Rule30.Two.Six.Valve.Archive
open Ray.Field (Board Calibrated)
open Ray (Label Table)
open Track (Machine Line Listen)
open Dual (offset Encodes)
open Log (Entry)
variable {m : Nat} {s : Board} {u v q w : Machine m} {a : Entry m}
variable {k d y : Nat} {j l : Label m} {z : Line}

theorem Link.reload (h : Calibrated s) (e : Link s u v k) (r : Earlier s u v)
    (g : Encodes s u a) (p : data a.2=digit (Prime.pack 0 y)) :
    Reload (arrival s v k) u v 1 q ↔
    Square.Recover (arrival s v k) v.first 1 (revised a v.pc y) q := by
  rw [←same_request p g.valid.1]
  apply Archive.reload (h.after _) (by decide) (e.saved r g) g.digits
    (by rw [g.digits];exact g.valid.1)
  rw [←Dual.Pulse.layout g]
  exact r.room

theorem Link.ready (h : Calibrated s) (e : Link s u v k) (g : State s u ⟨j,0,y⟩)
    (t : State s v ⟨l,1,y⟩) (p : data a.2=digit (Prime.pack 0 y)) :
    ∃ q, Square.Recover (arrival s v k) v.first 1 (revised a v.pc y) q ∧
      Encodes (arrival s v k) q (revised a v.pc y) := by
  obtain ⟨w,f,x⟩ := e.prior t.choose_spec.1
  have b := e.pinned g a
  rw [offset,x] at b
  rw [x]
  exact Square.resume (h.after _) f (allowed p _) (by decide) b

theorem route (h : Calibrated s) (g : State s u ⟨j,0,y⟩) (t : State s v ⟨l,1,y⟩)
    (r : Earlier s u v) : ∃ k q, Route s u v k q := by
  obtain ⟨a,f,b⟩ := g
  have g' : State s u ⟨j,0,y⟩ := ⟨a,f,b⟩
  have p : data a.2=digit (Prime.pack 0 y) := congrArg Six.State.data b
  obtain ⟨k,d⟩ := cross h f t.choose_spec.1 r
  have e := d.link h f t.choose_spec.1 r
  obtain ⟨_,x,_⟩ := e.ready h g' t p
  exact ⟨k,_,d,(e.reload h r f p).mpr x⟩

theorem Route.unique (h : Calibrated s) (g : State s u ⟨j,0,y⟩) (t : State s v ⟨l,1,y⟩)
    (r : Earlier s u v) (e : Route s u v k q) (b : Route s u v d w) :
    k=d ∧ q=w := by
  obtain ⟨a,f,x⟩ := g
  have p : data a.2=digit (Prime.pack 0 y) := congrArg Six.State.data x
  have k0 := e.1.link h f t.choose_spec.1 r
  have d0 := b.1.link h f t.choose_spec.1 r
  have y0 := k0.timing.trans d0.timing.symm
  subst d
  exact ⟨rfl,((k0.reload h r f p).mp e.2).unique ((k0.reload h r f p).mp b.2)⟩

theorem Route.effect (h : Calibrated s) (g : State s u ⟨j,0,y⟩) (t : State s v ⟨l,1,y⟩)
    (r : Earlier s u v) (e : Route s u v k q) :
    State (arrival s v k) q ⟨l,count y,y⟩ ∧
    k=2^(offset v)*(if y=0 then 2 else 1) ∧
    (s.after (v.port.now+k+q.port.now)).read (offset q)=(s.after u.port.now).read (offset u+2) := by
  obtain ⟨a,f,b⟩ := g
  have g' : State s u ⟨j,0,y⟩ := ⟨a,f,b⟩
  have p : data a.2=digit (Prime.pack 0 y) := congrArg Six.State.data b
  have d0 := e.1.link h f t.choose_spec.1 r
  obtain ⟨w,x,m0⟩ := d0.ready h g' t p
  have eq := (d0.reload h r f p).mp e.2
  rw [←eq.unique x] at m0
  refine ⟨⟨_,m0,?_⟩,d0.wait h g' t r,?_⟩
  · rw [Finite.view,represented p,Six.encode,revised,t.pc]
  have p0 : q.first=v.first := by obtain ⟨_,_,_,_,_,_,_,rfl⟩ := eq;rfl
  rw [←Log.after_add,offset,p0]
  exact (eq.kept (h.after _) (by omega)).trans d0.live

theorem Route.read (h : Calibrated s) (g : State s u ⟨j,0,y⟩) (t : State s v ⟨l,1,y⟩)
    (r : Earlier s u v) (e : Route s u v k q) (a : Listen (arrival s v k) q.port z) :
    Dual.raw (arrival s v k) q z true=(s.after u.port.now).read (offset u+2) := by
  obtain ⟨b,_,x⟩ := e.effect h g t r
  have l0 := b.choose_spec.1.extent
  change Track.raw (arrival s v k) z q.port.now (offset q)=_
  rw [a.raw_eq (show Calibrated (arrival s v k) from h.after _) (by omega),arrival,Log.after_add,x]

end Rule30.Two.Six.Valve.Archive
