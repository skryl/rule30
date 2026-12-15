import Rule30.CompassBellCrestTempoFieldTapRead
import Rule30.CompassQueueFlareColumnScheduled
import Rule30.CompassQueueFlareHeartbeatPrograms

/-!
A single ordinary column is the oscillator. The same test works
on full histories containing remote diagnostic interventions.
Time zero remains the origin even after an edit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.FieldBeat
open Column.Heartbeat (pulse)

def date (t : Nat) := 314+209*t
def column (x : Row) (i : Nat) := run x i 2
def lost (y : Nat → Bool) (t : Nat) := 11≤t ∧ y (t-11)=true ∧ y t=false
def breaks (y : Nat → Bool) (t : Nat) :=
  lost y t ∧ ∀ i,11≤i → i<t → y i=y (i-11)
def clock (y : Nat → Bool) (d : Nat) (b : Bool) :=
  11≤d ∧ (∀i,i<d ∨ b=false → y i=pulse i) ∧
    (b=true → pulse d=true ∧ y d=false)

variable {x z : Row} {y : Nat → Bool} {t d : Nat} {b c : Bool}

theorem periodic (i : Nat) : pulse (i+11)=pulse i := by
  rw [pulse,pulse,show (i+11)%11=i%11 by omega]

theorem clock.continues (h : clock y d b) (l : b=false) :
    (∀ i,y (i+11)=y i) ∧ ∀p,0<p → (∀i,y (i+p)=y i) → 11≤p := by
  have a (i : Nat) := h.2.1 i (Or.inr l)
  refine ⟨fun i => by rw [a,a,periodic],?_⟩
  intro p u g
  apply Column.Heartbeat.least (n:=0) u
  intro i
  rw [Column.Heartbeat.pattern,Column.Heartbeat.pattern,Nat.mul_zero,Nat.add_zero,Nat.add_zero,
    ←a,←a,g]

theorem clock.time (h : clock y d b) (i : Nat) :
    breaks y i ↔ b=true ∧ i=d := by
  have early (s : Nat) (a : 11≤s) (u : s<d ∨ b=false) : y s=y (s-11) := by
    rw [h.2.1 s u,h.2.1 _ (by exact u.imp_left (by omega)),←periodic (s-11),Nat.sub_add_cancel a]
  have event (l : b=true) : breaks y d := by
    obtain ⟨g,v⟩ := h.2.2 l
    have r := h.1
    refine ⟨⟨r,?_,v⟩,fun s a u => early s a (Or.inl u)⟩
    rw [h.2.1 _ (by omega),←periodic (d-11),Nat.sub_add_cancel r,g]
  constructor
  · intro q
    have v : ¬(i<d ∨ b=false) := by
      intro u
      have z := early i q.1.1 u
      rw [q.1.2.1,q.1.2.2] at z
      contradiction
    have l : b=true := by cases b with | false => exact False.elim (v (Or.inr rfl)) | true => rfl
    refine ⟨l,?_⟩
    by_cases r : d<i
    · have z := q.2 d h.1 r
      have a := event l
      rw [a.1.2.1,a.1.2.2] at z
      contradiction
    omega
  rintro ⟨l,rfl⟩
  exact event l

theorem clock.event (h : clock y d b) : (∃i,lost y i) ↔ b=true := by
  constructor
  · rintro ⟨i,r,g,l⟩
    apply (show b≠false → b=true by cases b <;> simp)
    intro p
    have a := (h.continues p).1 (i-11)
    rw [Nat.sub_add_cancel r,g,l] at a
    contradiction
  intro p
  exact ⟨d,((h.time d).mpr ⟨p,rfl⟩).1⟩

theorem earlier (h : Key.Open (run x t) (Focus.station t) b)
    (i : Nat) (u : i<t) : run x i 2=pulse i := by
  have v := Column.before (Column.prepared h) (t:=i)
    (fun j l => Key.before (Key.starting (Key.exterior h
      (by unfold Focus.station Key.address gate;omega) (by unfold Focus.station;omega)))
      h j (by omega))
  exact v.trans (Column.Heartbeat.pattern 0 i)

theorem phase (t i : Nat) :
    Column.Heartbeat.high (Focus.station t-10) i=pulse (t+i) := by
  rw [Column.Heartbeat.pattern,pulse,pulse,
    show (i+7*(Focus.station t-10))%11=(t+i)%11 by unfold Focus.station;omega]

theorem full (h : Key.Open (run x t) (Focus.station t) b)
    (g : Key.Open z (Focus.station t) c)
    (f : ∀i<t,y i=run x i 2) (w : ∀i,y (t+i)=run z i 2) :
    clock y (date t) (z (Key.tap (Focus.station t)) == c) := by
  have l : 10≤Focus.station t := by unfold Focus.station;omega
  have a := Column.ready g l
  have lead : t≤date t := by unfold date;omega
  refine ⟨by unfold date;omega,?_,?_⟩
  · intro i u
    by_cases e : i<t
    · rw [f i e,earlier h i e]
    have eq : y i=run z (i-t) 2 := by
      have r := w (i-t)
      rwa [Nat.add_sub_of_le (by omega : t≤i)] at r
    rw [eq,←Nat.add_sub_of_le (by omega : t≤i),Nat.add_sub_cancel_left,←phase]
    by_cases r : z (Key.tap (Focus.station t))=c
    · obtain ⟨_,prior,_,_⟩ := Column.Heartbeat.clock (t:=date t-t) a (by
        rw [show date t-t+1=3+26*(Focus.station t+2) by unfold date Focus.station;omega]
        exact Key.posted g r)
      rw [beq_iff_eq.mpr r] at u
      exact prior _ (by simp at u;omega)
    exact Column.Heartbeat.forever a (fun q => r ((Key.atRest g).mp q)) _
  intro r
  obtain ⟨_,_,hi,lo⟩ := Column.Heartbeat.clock (t:=date t-t) a (by
    rw [show date t-t+1=3+26*(Focus.station t+2) by unfold date Focus.station;omega]
    exact Key.posted g (beq_iff_eq.mp r))
  have e := w (date t-t)
  rw [phase,Nat.add_sub_of_le lead] at hi
  rw [Nat.add_sub_of_le lead,lo] at e
  exact ⟨hi,e⟩

theorem ordinary (h : Key.Open (run x t) (Focus.station t) b) :
    clock (column x) (date t) (run x t (Key.tap (Focus.station t)) == b) :=
  full h h (fun _ _ => rfl) (fun i => by rw [column,run_add])

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.FieldBeat
