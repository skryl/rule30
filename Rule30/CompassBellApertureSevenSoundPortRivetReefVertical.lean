import Rule30.CompassBellApertureSevenSoundPortRivetReefVerdict

/-! A second observation uses only site −11, starting on the
original row. Its first 00100 ends when the local queue first
empties, nineteen ticks after the first lost high at site zero. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Reef
open Meter.Thirteen

variable {x : Row} {y : Nat → Row} {t j : Nat}

theorem dormant (h : ∀i≤t,y i (-11)=ground (8+i) 11) : ¬Meter.Thirteen.alarm y t := by
  let z : Nat → Row := fun i=>if i<10 then (fun _=>Meter.Thirteen.beat 11 i) else y (i-10)
  have q (i : Nat) (l : i≤10+t) : z i (-11)=Meter.Thirteen.beat 11 i := by
    unfold z
    split
    · rfl
    rw [h _ (by omega),Meter.Thirteen.beat,ground,ground,field,field,show (8+(i-10))%13=(11+i)%13 by omega]
  rintro ⟨l,a,b,c,d,e⟩
  apply Meter.Thirteen.dormant q
  exact ⟨by omega,
    by simp only [z,if_neg (by omega : ¬10+t-4<10),show 10+t-4-10=t-4 by omega];exact a,
    by simp only [z,if_neg (by omega : ¬10+t-3<10),show 10+t-3-10=t-3 by omega];exact b,
    by simp only [z,if_neg (by omega : ¬10+t-2<10),show 10+t-2-10=t-2 by omega];exact c,
    by simp only [z,if_neg (by omega : ¬10+t-1<10),show 10+t-1-10=t-1 by omega];exact d,
    by simp only [z,if_neg (by omega : ¬10+t<10),show 10+t-10=t by omega];exact e⟩

theorem shifted (a : 4≤t) :
    Meter.Thirteen.alarm (run (run x 3)) t ↔ Meter.Thirteen.alarm (run x) (3+t) := by
  simp only [Meter.Thirteen.alarm,←run_add,show 3+t-4=3+(t-4) by omega,
    show 3+t-3=3+(t-3) by omega,show 3+t-2=3+(t-2) by omega,
    show 3+t-1=3+(t-1) by omega,a,show 4≤3+t by omega]

theorem Ready.earliest (h : Ready x) (a : t<7) : ¬Meter.Thirteen.alarm (run x) t := by
  apply dormant
  intro i l
  by_cases d : i<3
  · exact (reach h.lower h.front).1 i d |>.1 11
  obtain ⟨k,rfl⟩ : ∃k:Nat,i=3+k := ⟨i-3,by omega⟩
  rw [run_add,←Nat.add_assoc]
  rcases h.admit.dichotomy with v|⟨m,u⟩
  · exact (v.2.1 k).1
  exact u.2.2.2.1.1 k (by omega)

theorem Ready.vertical (h : Ready x) (l : Loss x j) :
    FirstAt (Meter.Thirteen.alarm (run x)) (13*j+23) ∧ tape (run x (13*j+23))=[] := by
  have z := l.release.2.2.2.2.1
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [show 13*j+23=3+(13*j+20) by omega,←shifted (by omega)]
    exact z.1
  · intro i p
    by_cases d : i<7
    · exact h.earliest d
    obtain ⟨k,rfl⟩ : ∃k:Nat,i=3+k := ⟨i-3,by omega⟩
    rw [←shifted (by omega)]
    exact z.2 _ (by omega)
  rw [show 13*j+23=3+(13*j+20) by omega,run_add]
  exact l.release.empty.1

theorem Ready.quiet (h : Ready x) (v : Quiet x) (t : Nat) : ¬Meter.Thirteen.alarm (run x) t := by
  by_cases d : t<7
  · exact h.earliest d
  obtain ⟨k,rfl⟩ : ∃k:Nat,t=3+k := ⟨t-3,by omega⟩
  rw [←shifted (by omega)]
  exact ((h.steady v).2.2.2 k).2.1

theorem Ready.all (h : Ready x) :
    (∃t,Meter.Thirteen.alarm (run x) t) ↔ Sound.alarmBit.eventually x := by
  rcases h.cases with ⟨q,s⟩|⟨j,_,v⟩
  · exact iff_of_false (fun ⟨_,m⟩=>h.quiet q _ m) (fun ⟨_,m⟩=>(s.1 _).1.silent m)
  exact iff_of_true ⟨_,(h.vertical v).1.1⟩ ⟨_,v.fires⟩

end Reef

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
