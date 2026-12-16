import Rule30.WatchHeadCanalSoloSignal

/-! The same one-column test works after any replacement of
the entire half-line starting with the chosen cell. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo
namespace Gate
open Tow.Chime (beat trip noTrip)
set_option maxRecDepth 10000

def first (f : Nat → Bool) (t n : Nat) :=
  (∀s<due t n, f s=beat s) ∧ f (due t n)=true ∧ beat (due t n)=false ∧
  trip f (due t n-11) ∧ ∀s<due t n-11,¬trip f s

def Verdict (f : Nat → Bool) (t n : Nat) (b : Bool) :=
  if b then f=beat else first f t n

theorem read {f : Nat → Bool} {t n : Nat} {b : Bool}
    (h : Verdict f t n b) : (∃s,trip f s) ↔ b=false := by
  cases b
  · exact iff_of_true ⟨_,(show first f t n from h).2.2.2.1⟩ rfl
  change f=beat at h
  rw [h]
  exact iff_of_false (fun ⟨s,z⟩ => noTrip s z) (by decide)

theorem result {t n : Nat} {b : Bool} {y : Nat → Row}
    (h : Ready (y t) (port t n) b)
    (q : ∀s<t,y s 0=beat s)
    (g : ∀r,y (t+r)=run (y t) r) :
    Verdict (fun s => y s 0) t n b := by
  have e (s : Nat) (l : b=true ∨ s<due t n) : y s 0=beat s := by
    by_cases z : s<t
    · exact q _ z
    rw [show s=t+(s-t) by omega,g]
    exact active h _ (l.imp_right (by omega))
  cases b with
  | true => exact funext (fun s => e s (.inl rfl))
  | false =>
    have v : 11≤due t n := by unfold due;omega
    have d : y (due t n) 0=true := by
      rw [due,Nat.add_assoc,g]
      exact pulse h
    obtain ⟨w,r,o⟩ := closing t n
    refine ⟨fun s l => e s (.inr l),d,o,?_,?_⟩
    · rw [trip,show due t n-11+1=due t n-10 by omega,show due t n-11+11=due t n by omega]
      exact ⟨(e _ (.inr (by omega))).trans w,(e _ (.inr (by omega))).trans r,d⟩
    intro s l z
    apply noTrip s
    exact ⟨(e _ (.inr (by omega))).symm.trans z.1,
      (e _ (.inr (by omega))).symm.trans z.2.1,(e _ (.inr (by omega))).symm.trans z.2.2⟩

variable (t n : Nat) (x : Row)

theorem verdict : Verdict (fun s => run (stage t n x) s 0) t n (run x t (port t n)) :=
  result (y:=run (stage t n x)) (ready t n x) (preceding t n x) (run_add _ _)

theorem alarm : heard (stage t n x) ↔ run x t (port t n)=false :=
  read (verdict t n x)

def experiment (z : Row) (s : Nat) :=
  if s<t then run (stage t n x) s else run (dock t n z) (s-t)

theorem replacement (z : Row) :
    Verdict (fun s => experiment t n x z s 0) t n (z (port t n)) := by
  apply result (y:=experiment t n x z)
  · rw [experiment,if_neg (by omega),Nat.sub_self,run]
    constructor
    · exact fun i hi => if_pos hi
    · intro i hi
      rw [dock,if_neg (by omega),if_pos (by omega),
        show (port t n-32+↑i-(port t n-32)).toNat=i by omega]
    exact fixed _ _ _ _ (Int.le_refl _)
  · intro i l
    rw [experiment,if_pos l]
    exact preceding t n x i l
  intro r
  rw [experiment,experiment,if_neg (by omega),if_neg (by omega),
    Nat.add_sub_cancel_left,Nat.sub_self,run]

end Gate
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo
