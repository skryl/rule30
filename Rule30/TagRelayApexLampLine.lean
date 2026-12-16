import Rule30.TagRelayApexLampCone
import Rule30.ForwardLoomBeamDelay

/-! A receiver may be arbitrarily far from its source. A sender
provides a guarded start after a short computation and ordinary
evolution thereafter. A link copies a sufficient right-hand cone.
The initial transient remains unconstrained behind its blank front. -/
namespace Rule30.TagRelay.Apex.Pin.Lamp.Line
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Serial (Edits)
open ForwardLoom.Beam (cap)
set_option Elab.async false

structure Sender (r : Nat → Row) (b : Bool) : Prop where
  guarded : ∃i,Ready (r 120972) Live.control i ∧ i≠5 ∧
    Live.select i=label (Retry.source b)
  clear : ∀t : Nat,cap (r t) (42+↑t)
  live : ∀t,r (120972+t)=run (r 120972) t

structure Link (r z : Nat → Row) (d w : Nat) : Prop where
  clear : ∀t : Nat,cap (z t) (42+↑t-↑d)
  copy : ∀t : Nat,120972≤t → t≤662650 → ∀j : Int,↑t-↑w≤j → z (d+t) j=r t j
  live : ∀t,z (d+662650+t)=run (z (d+662650)) t

def feed (z : Nat → Row) (d : Nat) (e : Edits) (t : Nat) :=
  if t<d+662650 then z t else trace (z (d+662650)) e (t-(d+662650))

variable {r z : Nat → Row} {d w t : Nat} {b : Bool}

theorem feed_at (z : Nat → Row) (d : Nat) (e : Edits) (j : Nat) :
    feed z d e (d+662650+j)=trace (z (d+662650)) e j := by
  rw [feed,if_neg (by omega),Nat.add_sub_cancel_left]

theorem Link.raw (g : Link r z d w) : feed z d Serial.quiet=z := by
  funext t
  by_cases l : t<d+662650
  · rw [feed,if_pos l]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  rw [feed_at,Lamp.raw,←g.live]

theorem Sender.prepared (s : Sender r b) : Prepared (r 662650) b := by
  obtain ⟨i,a,_,q⟩ := s.guarded
  have p := Bridge.update Live.select (y:=tape 0) a
  rw [←s.live,q] at p
  exact p

theorem Sender.blank (s : Sender r b) : Lamp.blank r 120972 := by
  obtain ⟨i,a,_,_⟩ := s.guarded
  intro j l u
  rw [s.live]
  exact (Beacon.Long.complete Live.select (y:=tape 0) a).blank _ l u

theorem Sender.test (s : Sender r b) (e : Edits) (dense : Bool) (t : Nat) :
    Lamp.test (feed r 0 e) dense t ↔ ∃k,t=Live.showAt k ∧ Retry.fired b e=true ∧
      Retry.block (Retry.delivered (r 662650) e) (k+1)=Retry.flag := by
  obtain ⟨i,a,z,_⟩ := s.guarded
  exact Live.listen a z (by intro j h;rw [feed,if_pos (by omega),s.live])
    s.prepared (feed_at r 0 e) _ _

/-- Although data is edited at the remote pin only, the comparison
orbit on the original board uses the same pin replacements. -/
theorem Link.read (g : Link r z d w) (e : Edits) (l : 120972≤t)
    (j : Int) (a : ↑t-↑w≤j) :
    feed z d e (d+t) j=feed r 0 e t j := by
  by_cases u : t<662650
  · rw [feed,if_pos (by omega),feed,if_pos (by omega)]
    exact g.copy _ l (by omega) j a
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt u)
  have c : ∀j : Int,↑(662650:Nat)-↑w≤j → z (d+662650) j=r 662650 j :=
    g.copy _ (by decide) (by decide)
  rw [←Nat.add_assoc,feed_at,feed,if_neg (by omega),Nat.zero_add,Nat.add_sub_cancel_left]
  exact Live.trace_cone c e _ _ (by omega)

theorem Link.early (g : Link r z d w) (s : Sender r b) (h : 122278≤w)
    (e : Edits) (dense : Bool) (l : t<d+120972) :
    ¬test (feed z d e) dense t := by
  intro u
  by_cases f : d+120972≤t+146940
  · apply gap u l f
    intro j v p
    rw [feed,if_pos (by omega),Nat.add_assoc,g.copy _ (by omega) (by omega) _
      (by unfold sensor;omega)]
    exact s.blank _ v p
  have a := u 1 (by decide) (Or.inr (Or.inl (by decide)))
  rw [feed,if_pos (by omega),g.clear _ _ (by unfold sensor;omega),
      show Beacon.word 1=true by decide +kernel] at a
  contradiction

theorem Link.compare (g : Link r z d w) (e : Edits) (l : 120972≤t)
    (h : t+147852≤w) (dense : Bool) :
    test (feed z d e) dense (d+t) ↔ test (feed r 0 e) dense t := by
  have a (j : Nat) (k : j<146969) :
      feed z d e (d+t+j) sensor=feed r 0 e (t+j) sensor := by
    rw [Nat.add_assoc,g.read _ (by omega) _ (by unfold sensor;omega)]
  exact ⟨fun p j k c => (a _ k).symm.trans (p _ k c),fun p j k c => (a _ k).trans (p _ k c)⟩

theorem Link.reports (g : Link r z d w) (s : Sender r b) (e : Edits)
    (dense : Bool) (t : Nat) (h : t-d+147852≤w) :
    test (feed z d e) dense t ↔ ∃k,t=d+Live.showAt k ∧ Retry.fired b e=true ∧
      Retry.block (Retry.delivered (r 662650) e) (k+1)=Retry.flag := by
  by_cases a : t<d+120972
  · refine iff_of_false (g.early s (by omega) e dense a) ?_
    rintro ⟨k,p,_⟩
    rw [Live.formula] at p
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show d≤t by omega)
  rw [g.compare _ (by omega) (by omega),s.test]
  simp only [Nat.add_left_cancel_iff]

end Rule30.TagRelay.Apex.Pin.Lamp.Line
