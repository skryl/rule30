import Rule30.DoubleRelayPortFlowColumn

/-! A single bit reversal has no effect on the loading prefix of the
current or later maps. Nor can a change of the initial selector alter
that prefix. Thus the only possible differences are the flag pulses. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Flow
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

open Beat (trace)
open PeriodTest.Pulse

variable {f : Commands} {s r : Nat → State} {b c : Bool} {i m t : Nat}

theorem initialAgreement (f : Commands) (b c : Bool) (i : Nat) (v : t<1118) :
    trace (input f b) (6566*i+t)=trace (input f c) (6566*i+t) := by
  have a := (Stream.execute (script f) (initialBit b) i).1
  have d := (Stream.execute (script f) (initialBit c) i).1
  rw [(regular f).clock] at a d
  rw [trace,trace,run_add,run_add]
  exact PeriodTest.early (regular f i) a.prepared d.prepared v

theorem Path.spliceAgreement (h : Path f 0 (run (input f b) 663) s)
    (a : Path f m (flip (run (input f b) (Serial.writeTime m))) r)
    (i : Nat) (v : t<1118) :
    spliceColumn f b m (6566*i+t)=trace (input f b) (6566*i+t) := by
  rw [spliceColumn,splice]
  split
  · rfl
  next ge =>
    unfold Serial.writeTime at ge
    by_cases e : i=m
    · subst i
      have u : PeriodTest.Answer (run (input f b) (Serial.writeTime m))
          (Stream.tape (script f) (m+1)) (s m) := h.written m
      have w : PeriodTest.Answer (flip (run (input f b) (Serial.writeTime m)))
          (Stream.tape (script f) (m+1)) (r 0) := a 0
      have eq := w.before u (t:=t-663) (by omega)
      rw [show 6566*m+t-Serial.writeTime m=t-663 by unfold Serial.writeTime;omega]
      rw [trace,trace,←run_add,show Serial.writeTime m+(t-663)=6566*m+t by unfold Serial.writeTime;omega] at eq
      exact eq
    have u := (a (i-m-1)).arrival
    rw [show m+(i-m-1)+1=i by omega] at u
    have w := (Stream.execute (script f) (initialBit b) i).1
    rw [(regular f).clock] at w
    rw [show 6566*i+t-Serial.writeTime m=6566*(i-m-1)+5903+t by unfold Serial.writeTime;omega,
      run_add,run_add,trace,run_add]
    exact PeriodTest.early (regular f i) u.prepared w.prepared v

theorem compare {x y : Nat → Bool} (a : View x s) (d : View y r)
    (e : ∀ i j,j<1118 → x (6566*i+j)=y (6566*i+j)) (t : Nat) :
    x t≠y t ↔ ∃ i,t=6566*i+1253 ∧ ¬(s i=0 ↔ r i=0) := by
  have aux (i j : Nat) (v : j<6566) :
      x (6566*i+j)≠y (6566*i+j) ↔ j=1253 ∧ ¬(s i=0 ↔ r i=0) := by
    by_cases l : j<1118
    · exact iff_of_false (fun z => z (e i j l)) (by rintro ⟨a,_⟩;omega)
    have b : 1118≤j := by omega
    rw [a i j b v,d i j b v,PeriodTest.exceptional b,PeriodTest.exceptional (q:=r i) b]
    by_cases z : j=1253 <;> simp [z,decide_eq_decide]
  constructor
  · intro h
    have u := aux (t/6566) (t%6566) (by omega)
    rw [Nat.div_add_mod] at u
    obtain ⟨l,c⟩ := u.mp h
    exact ⟨_,by rw [←l,Nat.div_add_mod],c⟩
  rintro ⟨i,rfl,c⟩
  exact (aux i _ (by decide)).mpr ⟨rfl,c⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Flow
