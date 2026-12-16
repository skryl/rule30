import Rule30.TagRelayApexImprint

/-! Lifting the row detector to a receiver with a blank approach.
The length bound includes the entire strip, up to its westernmost
site. No station memory or evaluation of the future is required. -/
namespace Rule30.TagRelay.Apex.Pin.Lamp.Imprint
open Line (Sender Link)
open Serial (Edits)
set_option Elab.async false

def time (k : Nat) := 5540281+2709795*k

theorem date (k : Nat) : Live.showAt k=time k+2109 := by
  rw [Live.formula]
  unfold time
  omega

def Sound (z : Nat → Row) :=
  ∀t,Stamp.detector.fires (z t) → test z true (t+2109)

theorem regular (x : Row) : Sound (run x) :=
  fun t m => implies m (run_add x t)

theorem same {x y : Row}
    (g : ∀j : Int,-149961≤j → j<29 → x j=y j) :
    Stamp.detector.fires x ↔ Stamp.detector.fires y := by
  unfold Stamp.detector
  rw [Stamp.fires,Stamp.fires]
  exact ⟨fun h j l u => (g j l u).symm.trans (h j l u),
    fun h j l u => (g j l u).trans (h j l u)⟩

theorem quiet {x : Row} (g : ForwardLoom.Beam.cap x 0) :
    ¬Stamp.detector.fires x := by
  intro h
  have p := (Stamp.fires _ x).mp h 4 (by decide) (by decide)
  rw [g _ (by decide),show Stamp.template 4=true by decide +kernel] at p
  contradiction

variable {r z : Nat → Row} {d w t : Nat} {b : Bool} {e : Edits}

theorem sensor (g : Link r z d w) (s : Sender r b) (u : Sound z)
    (e : Edits) (a : t-d+149961≤w) :
    Stamp.detector.fires (Line.feed z d e t) ↔ test (Line.feed z d e) true (t+2109) := by
  by_cases l : t<d+662650
  · have p : t+2109-d+147852≤w := by omega
    refine iff_of_false ?_ ?_
    · rw [Line.feed,if_pos l]
      intro m
      obtain ⟨_,k,q⟩ := (g.ordinary s true _ p).mp (u t m)
      rw [Live.formula] at q
      omega
    intro m
    obtain ⟨k,q,_⟩ := (g.reports s e true _ p).mp m
    rw [Live.formula] at q
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  rw [Nat.add_assoc d]
  have c : Stamp.detector.fires (Line.feed z d e (d+(662650+j))) ↔
      Stamp.detector.fires (Line.feed r 0 e (662650+j)) := by
    apply same
    intro k p _
    exact g.read _ (by omega) k (by omega)
  rw [c,Nat.add_assoc d,g.compare _ (by omega) (by omega)]
  have f (m : Nat) : Line.feed r 0 e (662650+m)=trace (r 662650) e m :=
    Line.feed_at r 0 e m
  rw [f,Nat.add_assoc]
  rw [Imprint.exact s.prepared]
  have h : ∀m,Line.feed r 0 e (662650+m)=trace (r 662650) e m := f
  exact (shift h _ _).symm

theorem accepted (g : Link r z d w) (s : Sender r b) (u : Sound z)
    (l : Retry.Erasures e) (a : t-d+149961≤w) :
    Stamp.detector.fires (Line.feed z d e t) ↔ b=true ∧ e 0=none ∧
      ∃k,t=d+time k ∧ e (5*k+6)=none ∧ e (5*k+7)=none := by
  rw [sensor g s u _ a,g.accepts s l _ _ (by omega)]
  simp only [date,←Nat.add_assoc,Nat.add_right_cancel_iff]

theorem ordinary (g : Link r z d w) (s : Sender r b) (u : Sound z)
    (a : t-d+149961≤w) :
    Stamp.detector.fires (z t) ↔ b=true ∧ ∃k,t=d+time k := by
  have h := sensor g s u Serial.quiet a
  rw [g.raw] at h
  rw [h,g.ordinary s _ _ (by omega)]
  simp only [date,←Nat.add_assoc,Nat.add_right_cancel_iff]

theorem reject (g : Link r z d w) (s : Sender r false) (u : Sound z)
    (e : Edits) (a : t-d+149961≤w) :
    ¬Stamp.detector.fires (Line.feed z d e t) := by
  rw [sensor g s u _ a]
  exact g.reject s _ _ _ (by omega)

theorem one_loss (g : Link r z d w) (s : Sender r true) (u : Sound z)
    (n : Nat) (a : t-d+149961≤w) :
    Stamp.detector.fires (Line.feed z d (Retry.miss n) t) ↔ ∃k,t=d+time k ∧ k≠n := by
  rw [sensor g s u _ a,g.one_loss s _ _ _ (by omega)]
  simp only [date,←Nat.add_assoc,Nat.add_right_cancel_iff]

theorem recovered (g : Link r z d w) (s : Sender r true) (u : Sound z)
    (n : Nat) (a : Live.erasedAt n+t+149961≤w) :
    Stamp.detector.fires (run (Line.drop z d n) t) ↔ ∃k,t=3895641+2709795*k := by
  rw [←g.after s (n:=n) (by omega),one_loss g s u _ (by unfold Line.arrival;omega)]
  constructor
  · rintro ⟨k,p,l⟩
    rw [Line.arrival,Live.time] at p
    unfold time at p
    exact ⟨k-n-1,by omega⟩
  rintro ⟨k,rfl⟩
  exact ⟨n+1+k,by rw [Line.arrival,Live.time,time];omega,by omega⟩

end Rule30.TagRelay.Apex.Pin.Lamp.Imprint
