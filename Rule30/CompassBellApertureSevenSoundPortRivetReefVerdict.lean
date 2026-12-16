import Rule30.CompassBellApertureSevenSoundPortRivetReefTrack

/-! The first warning, first 01 and first broken beat occur in a
fixed order. If no command issues, both visible markers and the
active queue law persist for all time. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Reef

def Quiet (x : Row) := ∀j, read (row x j)=false

def Steady (x : Row) :=
  (∀t,Rhythm (run x t) t ∧ warn (run x t)=false ∧ ¬hit (run x t) 0) ∧
    Meter.Thirteen.Active (run x 3)

variable {x : Row} {j t : Nat}

theorem Ready.noEarlier (h : Ready x) (a : ∀i<13*j,¬hit (run x i) 0) : Held x j := by
  induction j with
  | zero => intro k l;omega
  | succ j ih =>
    have v := ih (fun i l=>a _ (by omega))
    intro i l
    by_cases m : i<j
    · exact v i m
    rw [show i=j by omega]
    apply Bool.eq_false_iff.mpr
    intro r
    have g := (h.renew v).2.issue.mpr r
    rw [row,←run_add] at g
    exact a _ (by omega) g

theorem Ready.receives (h : Ready x) :
    Canal.First x 0 (13*j+3) ↔ Trigger x j := by
  refine ⟨fun a=>?_,fun v=>(h.loss v).arrival⟩
  have d := h.noEarlier (j:=j) (fun i l=>a.2 i (by omega))
  refine ⟨d,(h.renew d).2.issue.mp ?_⟩
  rw [row,←run_add]
  exact a.1

theorem Ready.steady (h : Ready x) (q : Quiet x) : Steady x := by
  have v (j : Nat) : Held x j := fun i _=>q i
  refine ⟨fun t=>⟨h.rhythm (v t) (by omega),h.earlyWarn (v (t+1)) (by omega),
    ((h.intact (v t)).1 t (by omega)).2⟩,h.admit.active ?_⟩
  intro k
  rw [Meter.Thirteen.requested,←run_add,Nat.add_comm,run_add]
  exact fun e=>Bool.false_ne_true ((q k).symm.trans (((h.renew (v k)).2.output).symm.trans e))

theorem Ready.cases (h : Ready x) : (Quiet x ∧ Steady x) ∨ ∃j,Trigger x j ∧ Loss x j := by
  by_cases a : Quiet x
  · exact .inl ⟨a,h.steady a⟩
  right
  simp only [Quiet,Classical.not_forall,Bool.not_eq_false] at a
  obtain ⟨i,g⟩ := a
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases b : Held x i
    · exact ⟨i,⟨b,g⟩,h.loss ⟨b,g⟩⟩
    simp only [Held,Classical.not_forall,not_imp,Bool.not_eq_false] at b
    obtain ⟨k,l,p⟩ := b
    exact ih _ l p

theorem Loss.firstBeat (h : Loss x j) :
    (∀u<13*j+4,pulse (run x u)=decide (u%13=4) ∧ ¬Sound.alarmBit.fires (run x u)) ∧
      pulse (run x (13*j+4))=false :=
  ⟨fun _ l=>⟨(h.before _ l).high,(h.before _ l).silent⟩,by simp [pulse,h.low]⟩

theorem Ready.verdict (h : Ready x) :
    ((∃t,warn (run x t)=true) ↔ Sound.alarmBit.eventually x) ∧
    ((∃t,hit (run x t) 0) ↔ Sound.alarmBit.eventually x) ∧
    ((∃t,Meter.Thirteen.alarm (run (run x 3)) t) ↔ Sound.alarmBit.eventually x) ∧
    (Sound.alarmBit.eventually x ↔ ∃j,Trigger x j) := by
  rcases h.cases with ⟨_,z,q⟩|⟨j,r,a⟩
  · have n : ¬Sound.alarmBit.eventually x := fun ⟨t,u⟩=>(z t).1.silent u
    exact ⟨iff_of_false (fun ⟨t,v⟩=>Bool.false_ne_true ((z t).2.1.symm.trans v)) n,
      iff_of_false (fun ⟨t,v⟩=>(z t).2.2 v) n,
      iff_of_false (fun ⟨t,v⟩=>(q.2.2 t).2.1 v) n,
      iff_of_false n (fun ⟨_,v⟩=>n ⟨_,(h.loss v).fires⟩)⟩
  have m : Sound.alarmBit.eventually x := ⟨_,a.fires⟩
  exact ⟨iff_of_true ⟨_,a.request⟩ m,iff_of_true ⟨_,a.arrival.1⟩ m,
    iff_of_true ⟨_,a.release.2.2.2.2.1.1⟩ m,iff_of_true m ⟨_,r⟩⟩

end Reef

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
