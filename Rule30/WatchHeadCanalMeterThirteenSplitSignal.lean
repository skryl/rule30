import Rule30.WatchHeadCanalMeterThirteenSplitFlow

/-! The early and late branches use the same contact at +6.
On the late branch it stays high at tick 8 and falls at tick 21. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Split
open Two (Data)
open Cycle (date Miss Stop)

variable {x : Row} {p q : Data} {t : Nat}

theorem Start.opening (h : Start x p) (a : Bool) :
    Two.Port (history x (a,true) (date a.toNat)) true := by
  let j := date a.toNat
  obtain ⟨g,z,e,r⟩ := h.flow (a,true) (t:=j) (by cases a <;> decide +revert)
  have u : 4≤j := by unfold j date;omega
  rw [choose,if_neg (by omega)] at e
  refine ⟨g.phase (by unfold j date;omega),?_⟩
  intro i l
  have f : (z >>> 3)%2^6=12 := trigger a z e
  change (12:Nat).testBit i=_
  rw [←f,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and,Nat.testBit_shiftRight,
    show (1:Int)+↑i=(-2:Int)+↑(3+i:Nat) by omega]
  exact r _ (by omega)

theorem Start.sent (h : Start x p) (a : Bool) :
    let y := history x (a,true)
    Stop y a.toNat ∧ Miss y (bell a) := by
  rw [show bell a=date a.toNat+13 by cases a <;> rfl]
  apply Cycle.fromTwo (j:=a.toNat)
  · intro i l
    have b : date a.toNat≤edge (a,true) := by cases a <;> decide
    exact (h.flow _ (Nat.le_trans (Nat.le_of_lt l) b)).1 3
  · exact h.opening a
  exact future _ _ (by unfold date;omega)

theorem Start.firstHit (h : Start x p) (a : Bool) :
    FirstAt (fun i => hit (history x (a,true) i) 0) (13+13*a.toNat) := by
  have t : 13+13*a.toNat=date a.toNat+5 := by unfold date;omega
  rw [t]
  have e : date a.toNat≤edge (a,true) := by cases a <;> decide
  have f := (h.opening a).send
  refine ⟨?_,?_⟩
  · change hit (history x (a,true) (date a.toNat+5)) 0
    rw [future _ _ (by unfold date;omega)]
    exact f.2.now
  intro i l
  by_cases m : i<date a.toNat
  · exact (h.before _ (by omega)).2
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt m)
  change ¬hit (history x (a,true) (date a.toNat+k)) 0
  rw [future _ _ (by unfold date;omega)]
  exact (f.1.1 k (by omega)).2

theorem Start.seen (h : Start x p) (q : Data) (u : t≤20) :
    Seen (history x q t) (choose p q t) t := by
  rcases q with ⟨a,b⟩
  cases b
  · exact (h.flow (a,false) (by simp [edge];omega)).2
  cases a
  case true => exact (h.flow _ (by change t≤21;omega)).2
  induction t with
  | zero => exact h.initial
  | succ i ih =>
    by_cases e : i<13
    · exact (h.flow _ (by change i+1≤13;omega)).2
    have g := h.sent false
    have m := (ih (by omega)).advance (false,true) (g.2.1 i (by change i<21;omega))
      (by omega) (Or.inl (by omega))
    rw [choose,if_neg (by omega),if_neg (by omega)] at m
    rw [choose,if_neg (by omega)]
    exact m

def force (y : Nat → Row) := Cycle.inlet y 0

theorem Start.fast (h : Start x p) (q : Data) :
    let y := force (history x q)
    Stop y 0 ∧ Miss y 21 := by
  apply Cycle.fromTwo (j:=0)
  · intro i l
    rw [force,Cycle.inlet,Cycle.applyAt,splice.left l]
    exact (h.flow q (by unfold date at l;have := range q;omega)).1 3
  · rw [force,Cycle.inlet,Cycle.applyAt,splice.same]
    exact (h.ports q).set true
  exact fun _ => splice.after _

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Split
