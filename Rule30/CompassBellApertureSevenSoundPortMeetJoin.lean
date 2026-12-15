import Rule30.CompassBellApertureSevenSoundPortMeetEast

/-! The west front moves at exactly one cell per tick. Until it
arrives, the two preparations are noninteracting. At contact only
one cell differs from the incoming row. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meet
open Watched.Control.Seven.Edge Packet
open Sound.Port (West)
open Stride (lane lowerMany)

variable {m n t : Nat} {i : Int}

private theorem margin (l : m≤n) (h : t<date m) :
    West (run (east n) t) (run Compare.base t) (pin m+↑t+2) := by
  by_cases e : t<date m-8
  · exact (baseWest (steady (by unfold date at h;unfold contact;omega))).trim
      (by unfold pin;omega)
  have a := (nearby l).move (t-(date m-8))
  rw [←run_add,←run_add,show date m-8+(t-(date m-8))=t by omega] at a
  exact a.trim (by unfold pin;omega)

theorem covered (l : m≤n) (h : t≤date m) :
    West (run (row m n) t) (run (west m) t) (pin m+↑t) := by
  induction t with
  | zero =>
    exact fun i e => (sides m n).1 _ (by unfold pin date at e;omega)
  | succ t ih =>
    have u : West (run (row m n) t) (run (west m) t) (pin m+↑t+2) := by
      intro i hi
      by_cases b : i≤pin m+↑t
      · exact ih (by omega) i b
      rw [(flight m n t).2 i (by omega),(westFlight m t).2 i (by omega),margin l h i hi]
    exact (u.move 1).trim (by omega)

theorem split (l : m≤n) :
    run (row m n) (date m)=Sentry.flip (run (east n) (date m)) 7 := by
  funext i
  by_cases h : i≤7
  · rw [covered l (Nat.le_refl _) _ (by unfold pin;omega),target]
    have e := (close l).1
    rw [Sentry.flip,Sentry.flip,e _ (by unfold lane;omega)]
    rw [Tower.trial,Tower.trial,e _ (by unfold lane;omega)]
  rw [(flight m n _).2 i (by unfold pin;omega),Sentry.flip,Tower.trial,if_neg (by omega)]

theorem atRest (l : m≤n) : Locked (run (row m n) (date m)) 0 (date m) := by
  rw [split l]
  have w := steady (t:=date m) (n:=n) (by unfold date contact;omega)
  have a : Has (run Compare.base (date m)) (lane 0+1) 11 0x716 := by
    apply standard _ _ (by decide)
    simp only [show ∀u,ground (date m+12) u=ground 10 u by
      intro u;simp only [ground,field,show (date m+12)%13=10 by unfold date;omega]]
    decide +kernel
  refine ⟨?_,0x756,?_,?_⟩
  · intro i
    rw [Sentry.flip,Tower.trial,if_neg (by omega),w]
  · rw [show date m%13=11 by unfold date;omega]
    decide
  intro i hi
  have z : ∀u : Fin 11,(0x756:Nat).testBit u.val=
      if u.val=6 then !((0x716:Nat).testBit 6) else (0x716:Nat).testBit u.val :=
    by decide +kernel
  have c := (close l).1
  rw [Sentry.flip,Tower.trial,c 7 (by unfold lane;omega),c _ (by unfold lane;omega)]
  have v := z ⟨i,hi⟩
  dsimp only at v
  simp only [v,a i hi,a 6 (by decide),show (0:Int)+1+↑i=7 ↔ i=6 by omega]
  rfl

theorem settled (l : m≤n) (h : date m≤t) : Lower (run (row m n) t) 0 t := by
  have a := Stride.lockMore (u:=t) (atRest l) (t-date m) (by omega)
  rw [←run_add,show date m+(t-date m)=t by omega] at a
  exact a.1

theorem joined (l : m≤n) (g : t≤date m) :
    West (run (row m n) t) (run (west m) t) 0 := by
  intro i hi
  by_cases e : i≤pin m+↑t
  · exact covered l g i e
  rw [(flight m n t).2 i (by omega),(westFlight m t).2 i (by omega)]
  exact baseWest (steady (by unfold date at g;unfold contact;omega)) _ hi

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meet
