import Rule30.CompassBellCrestTempoFieldTapCode

/-! Any launch can be tested if its duration is supplied. For the
initial pass the duration uses just the consumed input prefix and
remaining length. Wrong phases are tested on the real orbit too. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.FieldTap
open Fast (shape)
open Pulse (Word)
open Plan (Target)
open CTS (initial next)
open Focus.Path (live elapsed)
open Rule30.HiddenTile.Difference.Pivot.Five.Stock (flip)

variable (p : Target) (w : Word) (k n : Nat)

theorem trajectory (i : Nat) (h : live p.prog w (i+1)) :
    let q := reader p w k n
    let u := elapsed p.prog w i
    let s := Focus.Path.state p.prog w i
    q.State s u ∧ q.parse (q.row u) (3*i) s.tape=true ∧
    ∃ t,0<t ∧ (∀ d,q.RawMove (shape p.prog) (q.row u) d ↔ d=t) ∧
      u+t=elapsed p.prog w (i+1) ∧ q.State (next s) (u+t) :=
  Focus.Path.move (loadedAt p w k n) rfl h

theorem addressed (f : Word → Nat × Nat) (z : f w=(k,elapsed p.prog w k))
    (h : live p.prog w k) :
    Prefix.alarm.eventually ((code p f).row w) ↔
      p.marked (Focus.Path.state p.prog w k) := by
  obtain ⟨a,l⟩ := Focus.Path.reaches h
  have g := response p w k _ f z l a
  exact g.2.2.2.2.2.2.1

def schedule (p : Target) (f : Word → Nat) (w : Word) :=
  let u := w.take (f w)
  (u.length,Focus.duration p.prog u (w.drop (f w)).length)

def install (p : Target) (f : Word → Nat) := code p (schedule p f)

theorem firstPass (f : Word → Nat) :
    Prefix.alarm.eventually ((install p f).row w) ↔
      p.marked (iterateSource next (initial p.prog w) (min (f w) w.length)) := by
  let u := w.take (f w)
  let v := w.drop (f w)
  let s := Focus.cfg p.prog (Focus.address u) (v++Focus.batch p.prog 0 u)
  have a : launch 0 w+Focus.duration p.prog u v.length=launch (3*u.length) s.tape := by
    have g := Focus.stamp p.prog u v
    rw [show u++v=w by unfold u v;rw [List.take_append_drop]] at g
    exact g
  have r := response p w u.length _ (schedule p f) rfl (s:=s) a rfl
  have t : iterateSource next (initial p.prog w) (min (f w) w.length)=s := by
    have g := Focus.complete p.prog u v
    rw [show u++v=w by unfold u v;rw [List.take_append_drop],
      show u.length=min (f w) w.length from List.length_take] at g
    exact g
  rw [t]
  exact r.2.2.2.2.2.2.1

theorem safe (f : Word → Nat) (g : ¬Halts next p.marked (initial p.prog w)) :
    ¬Prefix.alarm.eventually ((install p f).row w) :=
  fun h => g ⟨_,(firstPass p w f).mp h⟩

theorem endPass :
    Prefix.alarm.eventually ((install p List.length).row w) ↔
      Queue.phase p.prog (3*w.length)=p.mark ∧ (Focus.batch p.prog 0 w).head?=some true := by
  rw [firstPass,Nat.min_self]
  have h := Focus.complete p.prog w []
  rw [List.append_nil,List.nil_append] at h
  rw [h]
  rfl

theorem earlier (u v : Word) (i : Nat) (l : i<u.length) :
    let n := Focus.duration p.prog u v.length
    let q := reader p (u++v) u.length n
    let s := iterateSource next (initial p.prog (u++v)) i
    ∃ r<n,q.State s r ∧ q.parse (q.row r) (3*i) s.tape=true ∧
      ¬Prefix.alarm.fires (run q.x (q.P*r)) ∧ ¬Key.event (run q.x (q.P*r)) ∧
      ∃ d,0<d ∧ r+d≤n ∧ (∀ a,q.RawMove (shape p.prog) (q.row r) a ↔ a=d) ∧ q.State (next s) (r+d) := by
  let n := Focus.duration p.prog u v.length
  let q := reader p (u++v) u.length n
  have a := Focus.allPrior (loadedAt p (u++v) u.length n) (u:=u) (w:=v) rfl i l
  obtain ⟨r,f,s,b,g⟩ := a
  have z : Key.Open (run q.x (q.P*n+24)) (station (q.P*n)) false := opening _ _ _ _
  have x : Base q.x (site 0) 47 := fixed p (u++v) u.length n
  have e : q.P*r<q.P*n := Nat.mul_lt_mul_of_pos_left f q.positive
  have y := Key.clear (Key.starting x) z (u:=q.P*r) (by omega)
  exact ⟨r,f,s,b,by rw [Prefix.fires];exact y.1,fun h => (by have := y.2.mp h;omega),g⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.FieldTap
