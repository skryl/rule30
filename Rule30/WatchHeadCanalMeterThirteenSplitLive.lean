import Rule30.WatchHeadCanalMeterThirteenSplitSignal

/-! Both branches with b=0 keep the original clock and the
three-command rhythm indefinitely, including after slot edits. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Split
open Two (Data)
open Cycle (date)

variable {x : Row} {p : Data} {t : Nat}

theorem Start.locked (h : Start x p) (a : Bool) (l : 9≤t) :
    Locked (history x (a,false) t) 0 (11+t) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  clear l
  induction k with
  | zero =>
    obtain ⟨s,z,e,r⟩ := h.flow (a,false) (t:=9) (by simp [edge])
    change z∈frame (a,false) 9 at e
    refine ⟨s,_,locks a z e,?_⟩
    intro i l
    rw [show 2048=2^11 by decide,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and,
      Nat.testBit_shiftRight,show (0:Int)+1+↑i=(-2:Int)+↑(3+i:Nat) by omega]
    exact r _ (by omega)
  | succ k ih =>
    rw [show 9+(k+1)=9+k+1 by omega,future _ _ (by omega)]
    exact ih.step.2

theorem Start.waiting (h : Start x p) (a : Bool) : Cycle.Waiting (history x (a,false)) := by
  refine ⟨fun i => ?_,fun j => ?_⟩
  · by_cases l : i<9
    · exact h.before _ (by simp [edge];omega)
    have v := h.locked a (t:=i) (by omega)
    exact ⟨v.1,v.step.1⟩
  cases j with
  | zero =>
    have v := h.ports (a,false)
    simp only [Bool.and_false] at v
    exact v
  | succ k =>
    obtain ⟨g,z,e,u⟩ := h.locked a (t:=date (k+1)) (by unfold date;omega)
    have s : ∀v∈Canal.safe 6,v%2^6=44 := by decide +kernel
    rw [show (11+date (k+1))%13=6 by unfold date;omega] at e
    refine ⟨g.phase (by unfold date;omega),?_⟩
    intro i v
    change (44:Nat).testBit i=_
    rw [←s z e,Nat.testBit_mod_two_pow,decide_eq_true v,Bool.true_and]
    exact u _ (by omega)

theorem Start.boot (h : Start x p) (q : Data) (l : t<11) :
    readAt (history x q) t=(current (choose p q t) t).tape := by
  have u : time t≤20 ∧ (time t<4 ↔ t<4) := by
    have v : ∀i : Fin 11,time i.val≤20 ∧ (time i.val<4 ↔ i.val<4) := by decide +kernel
    exact v ⟨_,l⟩
  obtain ⟨z,e,r⟩ := h.seen q u.1
  have a : choose p q (time t)=choose p q t := by simp only [choose,u.2]
  rw [a] at e
  have f : (fun i : Fin 13 => history x q (time t) ↑i.val)=
      fun i => z.testBit (i.val+2) := by
    funext i
    rw [r _ (by omega),show (-2:Int)+↑(i.val+2:Nat)=↑i.val by omega]
  rw [readAt,if_pos l,f]
  exact views _ ⟨_,l⟩ z e

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Split
