import Rule30.CompassBellApertureSevenSoundEcho

/-! The first consecutive zeros at site minus seven end exactly
one full cycle after the first four-cell phase failure. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Echo
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Canal (Lower)

variable {x : Row} {t : Nat}

theorem period (i : Nat) : pulse (i+13)=pulse i := by
  rw [pulse,pulse,show (i+13)%13=i%13 by omega]

theorem safe (h : steady x) : ¬hears x := by
  rintro ⟨i,g,k⟩
  have f : run x (i+1) (-7)=false := k
  rw [h] at g f
  exact Bool.false_ne_true (f.symm.trans (never i g))

theorem Error.first (h : Error x t) : hears x ∧ ∀i,i+1<t → ¬low (run x i) := by
  refine ⟨⟨_,h.pair⟩,?_⟩
  rintro i l ⟨g,u⟩
  have f : run x (i+1) (-7)=false := u
  rw [h.before _ (by omega)] at g f
  exact Bool.false_ne_true (f.symm.trans (never i g))

theorem Error.lost (h : Error x t) :
    run x t (-7)=false ∧ run x (t-13) (-7)=true ∧
    ∀i,i+13<t → run x (i+13) (-7)=run x i (-7) := by
  have a := h.delay
  have e : run x (t-1+1) (-7)=false := h.pair.2
  rw [Nat.sub_add_cancel (by omega : 1≤t)] at e
  refine ⟨e,?_,?_⟩
  · rw [h.before _ (by omega),←period,Nat.sub_add_cancel a,h.high]
  intro i l
  rw [h.before _ l,h.before _ (by omega),period]

private theorem follows (h : Lower x 0 0) (q : ∀i≤t,face (run x i)=beat i) :
    Lower (run x t) 0 t := by
  induction t with
  | zero => exact h
  | succ t ih =>
    have a := ih (fun i l => q i (by omega))
    apply a.next
    intro g
    have p := reading (q (t+1) (by omega))
    have z := (inverted a ((Canal.atZero _).mpr g)).1
    change Rule30.step (run x t) 0=_ at p
    rw [p] at z
    exact (show ∀ b : Bool, b≠(!b) by decide) _ z

theorem continued (h : Lower x 0 0) (q : Rings x) : steady x :=
  fun _ => normal (follows h (fun j _ => q j))

private theorem moment (h : Lower x 0 0) (q : Break x t) (v : t%13=12) :
    Lower (run x (t-1)) 0 11 ∧ alarm.fires (run x (t-1)) := by
  have a := q.delay
  have z : Lower (run x (t-1)) 0 (t-1) :=
    follows h (fun i l => q.before i (by omega))
  have f : alarm.fires (run x (t-1)) := by
    apply Classical.byContradiction
    intro e
    have u := z.next (fun g => e ((Canal.atZero _).mpr g))
    change Lower (run x (t-1+1)) 0 (t-1+1) at u
    rw [Nat.sub_add_cancel (by omega : 1≤t)] at u
    exact ordinary _ ((Sound.normal u).symm.trans q.actual)
  exact ⟨z.phase (by omega),f⟩

theorem carry (h : Lower x 0 0) (q : Break x t) (v : t%13=12) :
    Error x (t+13) := by
  obtain ⟨z,f⟩ := moment h q v
  have r (i : Nat) (l : i≤14) : run x (t-1+i) (-7)=
      (if i=14 then false else pulse (11+i)) := by
    rw [run_add]
    exact response z f i l
  refine ⟨by omega,?_,?_,?_⟩
  · intro i k
    by_cases l : i<t
    · exact normal (follows h (fun j u => q.before j (by omega)))
    have m := r (i-(t-1)) (by omega)
    rw [show t-1+(i-(t-1))=i by omega,if_neg (by omega)] at m
    rw [m,pulse,pulse,show (11+(i-(t-1)))%13=i%13 by omega]
  · rw [period,pulse,v];rfl
  have g := r 13 (by decide)
  have p := r 14 (by decide)
  rw [show t-1+13=t+13-1 by omega] at g
  rw [show t-1+14=t+13-1+1 by omega] at p
  exact ⟨g,p⟩

theorem along (h : Lower x 0 0) (q : Break x t) (v : t%13=12) :
    triple.fires (run x (t+12)) ∧ ∀i<t+12,¬triple.fires (run x i) := by
  obtain ⟨z,f⟩ := moment h q v
  have l := q.delay
  refine ⟨?_,fun i e g => (carry h q v).first.2 i (by omega) (double g)⟩
  rw [show t+12=t-1+13 by omega,run_add]
  exact spatial z f

theorem absent (h : steady x) : ¬triple.eventually x :=
  fun ⟨_,g⟩ => safe h ⟨_,double g⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Echo
