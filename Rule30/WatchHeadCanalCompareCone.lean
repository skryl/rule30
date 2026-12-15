import Rule30.WatchHeadCanalCompare

/-! A finite certificate covers any right continuation, before and
after setting the one computed bit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare
open Watched (tick)

def Agree (x y : Row) (b : Int) : Prop := ∀ i≤b, x i=y i

variable {x y : Row} {b c : Int} {t k : Nat}

theorem Agree.after (h : Agree x y c) (d : Nat) :
    Agree (run x d) (run y d) (c-↑d) := by
  induction d with
  | zero => exact fun i l => h i (by omega)
  | succ d ih =>
    intro i l
    rw [run,run,Rule30.step,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem Agree.edit (h : Agree x y c) (j : Int) : Agree (flip x j) (flip y j) c := by
  intro i l
  by_cases q : i=j
  · subst j
    rw [flip,flip,trial,trial,h i l]
  rw [flip,flip,trial,trial,if_neg q,if_neg q,h i l]

theorem Agree.lower (h : Agree x y c) (l : Lower x b t) (r : b≤c) : Lower y b t := by
  intro i
  rw [←h _ (by omega),l]

theorem Agree.quiet (h : Agree x y c) (p : trace x b t k) (r : b+↑k≤c) :
    trace y b t k := by
  refine ⟨fun u m => ⟨(h.after u).lower (p.1 _ m).1 (by omega),?_⟩,
    (h.after k).lower p.2 (by omega)⟩
  rw [hit,←h.after u b (by omega),←h.after u (b+1) (by omega)]
  exact (p.1 _ m).2


def stamp (a : Bool) (t z : Nat) := if a then sends t z else sleeps t z

def Outcome (y : Row) (b : Int) (a : Bool) (d : Nat) : Prop :=
  if a then ∀ n : Nat, First y (b-41*↑n) (d+129*n) else Off y b

theorem certified {z : Nat} {a : Bool} (p : inspect (stamp a) k t z=true)
    (h : Agree (lay b t z) y c) (l : b+↑k+16≤c) : Outcome y b a k := by
  cases a with
  | true =>
    obtain ⟨v,f⟩ := signal p b
    exact fun n => (deliver (h.quiet v (by omega))
      (f.copy (fun i r => h.after k i (by omega))) n).1
  | false =>
    obtain ⟨v,w,e,r⟩ := inspected p b
    apply (h.quiet v (by omega)).off
    apply Locked.forever (t:=t+k)
    change sleeps (t+k) w=true at e
    rw [sleeps,decide_eq_true_eq] at e
    refine ⟨(h.after k).lower v.2 (by omega),w%2^11,e,?_⟩
    intro i hi
    rw [←h.after k _ (by omega),r,upper,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare
