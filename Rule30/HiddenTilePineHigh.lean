import Rule30.HiddenTilePineVeto

/-! The entire eastern half-line above a handoff is independent
of unconsumed jobs. This includes the part of the eastern suffix
that is never used by a local transfer certificate. -/
namespace Rule30.HiddenTile.Pine
open Difference.Pivot.Port (forward)

def Above (x z : Row) (j : Int) := ∀ i≥j,x i=z i

variable {x y z v : Row} {s b c : Bool} {j : Int} {n : Nat} {as es ds : List Job}

theorem Above.put (h : Above x z j) (a : Below x j (Pine.put j c y))
    (b : Below z j (Pine.put j c v)) : Above (step x) (step z) (j-1) := by
  have g : Above x z (j-2) := by
    intro i hi
    by_cases e : j≤i
    · exact h _ e
    rw [a _ (by omega),b _ (by omega),Pine.put,Pine.put,if_neg (by omega),if_neg (by omega)]
  intro i hi
  exact forward g 1 i (by omega)

theorem Above.lay (h : Above x z j) (a : Below x j (Pine.lay j n y))
    (b : Below z j (Pine.lay j n v)) : Above (run x n) (run z n) (j-↑n) := by
  induction n generalizing y v with
  | zero =>
    rw [Int.natCast_zero,Int.sub_zero]
    exact h
  | succ n ih =>
    rw [Pine.lay] at a b
    rw [run,run,show j-↑(n+1)=j-↑n-1 by omega]
    have p := walk a (u:=(0,0)) (by intro i q;exact False.elim (Nat.not_lt_zero _ q))
    have q := walk b (u:=(0,0)) (by intro i q;exact False.elim (Nat.not_lt_zero _ q))
    exact (ih a b).put p.1 q.1

theorem Above.lift (h : Above x z j) (a : Below x j (Pine.lift j c y))
    (b : Below z j (Pine.lift j c v)) : Above (run x 5492) (run z 5492) (j-5492) := by
  rw [Pine.lift] at a b
  rw [show (5492:Nat)=1+5491 from rfl,run_add,run_add,show j-5492=j-1-↑(5491:Nat) by omega]
  exact (h.put a b).lay a.restore b.restore

theorem Above.entry (h : Above x z j) (a : Entry x j s c b y) (f : Entry z j s c b v) :
    Above (run x 9815) (run z 9815) (j-7156) := by
  have p := h.lift a.2 f.2
  have u := (lifted a.2 a.1).1
  have w := (lifted f.2 f.1).1
  have q : Above (run x 5492) (run z 5492) (j-7157-4321) := by
    intro i hi
    by_cases e : j-5492≤i
    · exact p _ e
    rw [u _ (by omega),w _ (by omega),template,template,if_neg (by omega),if_neg (by omega)]
  intro i hi
  by_cases l : i=j-7156
  · rw [l,a.output.1,f.output.1]
  rw [show (9815:Nat)=5492+4323 from rfl,run_add,run_add]
  exact forward q _ _ (by omega)

theorem Above.after (h : Above x z j) (a : State x j s (as++es) y)
    (f : State z j s (as++ds) v) :
    Above (run x (elapsed as.length)) (run z (elapsed as.length)) (atSite j as.length) := by
  induction as generalizing x z j s with
  | nil =>
    rw [List.length_nil,atSite,Int.natCast_zero,Int.mul_zero,Int.sub_zero]
    exact h
  | cons e as ih =>
    rw [List.cons_append] at a f
    rw [List.length_cons,elapsed_succ,atSite_succ,run_add,run_add]
    exact ih (h.entry a.entry f.entry) a.next f.next

theorem relative (s : Bool) (as : List Job) (len : es.length=ds.length) :
    Above (run (load s (as++es)) (elapsed as.length))
      (run (load s (as++ds)) (elapsed as.length))
      (atSite (start (as++es).length) as.length) := by
  have e : (as++es).length=(as++ds).length := by
    rw [List.length_append,List.length_append,len]
  have p := initial s (as++es)
  have q := initial s (as++ds)
  rw [←e] at q
  apply Above.after _ p q
  intro i hi
  by_cases l : i=start (as++es).length
  · rw [l,p.1,q.1]
  rw [above _ _ _ (by omega),above _ _ _ (by rw [←e];omega),←e]

end Rule30.HiddenTile.Pine
