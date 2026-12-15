import Rule30.HiddenTileMapleVeto

/-! A shared prefix preserves the entire eastern half-line through
the physical handoff. Thus changing an entry of the next card
changes just one cell at the moment of decision. -/
namespace Rule30.HiddenTile.Maple
open Pine (Above Below)
open Difference.Pivot.Port (Card Prepared paint forward edit)

variable {x y z v : Row} {s : Bool} {j : Int} {n : Nat} {as cs ds : List Card} {c : Card}

theorem pushHigh (h : Above x z j) (a : Below x j (Spruce.push j n y))
    (b : Below z j (Spruce.push j n v)) : Above (run x n) (run z n) (j-↑n) := by
  induction n generalizing y v with
  | zero =>
    rw [Int.natCast_zero,Int.sub_zero]
    exact h
  | succ n ih =>
    rw [Spruce.push] at a b
    rw [run,run,show j-↑(n+1)=j-↑n-1 by omega]
    have p := Spruce.travel a (u:=(0,0)) (by intro i q;exact False.elim (Nat.not_lt_zero _ q))
    have q := Spruce.travel b (u:=(0,0)) (by intro i q;exact False.elim (Nat.not_lt_zero _ q))
    exact (ih a b).put p.1 q.1

theorem liftHigh (h : Above x z j) (a : Cedar.Entry x j s false y)
    (b : Cedar.Entry z j s false v) :
    Above (run x 8635) (run z 8635) (j-8635) := by
  have p := a.2
  have q := b.2
  rw [Cedar.prepare] at p q
  have g := (h.put p q).lay p.restore q.restore
  have u := (Pine.walk p.restore (u:=(0,0)) (by
    intro i r;exact False.elim (Nat.not_lt_zero _ r))).1
  have w := (Pine.walk q.restore (u:=(0,0)) (by
    intro i r;exact False.elim (Nat.not_lt_zero _ r))).1
  rw [show j-1-↑(6800:Nat)=j-6801 by omega] at g u w
  have e := pushHigh g u w
  rw [show j-6801-↑(1834:Nat)=j-8635 by omega,←run_add,←run_add] at e
  rw [show (8635:Nat)=1+(6800+1834) from rfl,run_add x,run_add z]
  exact e

theorem cedarHigh (h : Above x z j) (a : Cedar.Entry x j s false y)
    (b : Cedar.Entry z j s false v) :
    Above (run x 12958) (run z 12958) (j-8688) := by
  have p := liftHigh h a b
  have q : Above (run x 8635) (run z 8635) (j-8689-4321) := by
    intro i hi
    by_cases e : j-8635≤i
    · exact p _ e
    rw [a.lift.1 _ (by omega),b.lift.1 _ (by omega),Cedar.template,Cedar.template,
      if_neg (by omega),if_neg (by omega)]
  intro i hi
  by_cases l : i=j-8688
  · rw [l,a.output.1,b.output.1]
  rw [show (12958:Nat)=8635+4323 from rfl,run_add,run_add]
  exact forward q _ _ (by omega)

theorem advance (h : Above x z j) (a : State x j s (c::cs) y)
    (b : State z j s (c::ds) v) :
    Above (run x 12965) (run z 12965) (j-8695) := by
  have g : Above x z (j-14) := by
    intro i hi
    by_cases e : j≤i
    · exact h _ e
    rw [a.menu.2 _ (by omega),b.menu.2 _ (by omega),paint,paint,
      if_neg (by omega),if_neg (by omega)]
  have u := cedarHigh (fun i hi => forward g 7 i (by omega)) a.entry b.entry
  rw [←run_add,←run_add,show j-7-8688=j-8695 by omega] at u
  exact u

theorem preserved (h : Above x z j) (a : State x j s (as++cs) y)
    (b : State z j s (as++ds) v) :
    Above (run x (elapsed as.length)) (run z (elapsed as.length)) (atSite j as.length) := by
  induction as generalizing x z j s with
  | nil =>
    rw [List.length_nil,atSite,Int.natCast_zero,Int.mul_zero,Int.sub_zero]
    exact h
  | cons e as ih =>
    rw [List.cons_append] at a b
    rw [List.length_cons,elapsed_succ,atSite_succ,run_add,run_add]
    exact ih (advance h a b) a.next b.next

theorem relative (s : Bool) (as : List Card) (len : cs.length=ds.length) :
    Above (run (load s (as++cs)) (elapsed as.length))
      (run (load s (as++ds)) (elapsed as.length))
      (atSite (start (as++cs).length) as.length) := by
  have e : (as++cs).length=(as++ds).length := by
    rw [List.length_append,List.length_append,len]
  have p := initial s (as++cs)
  have q := initial s (as++ds)
  rw [←e] at q
  apply preserved _ p q
  intro i hi
  by_cases l : i=start (as++cs).length
  · rw [l,p.1,q.1]
  rw [above _ _ _ (by omega),above _ _ _ (by rw [←e];omega)]

theorem entries (s : Bool) (as : List Card) (c : Card) (cs : List Card) (l r : Bool) :
    run (load s (as++c.flip l r::cs)) (elapsed as.length)=
      edit (run (load s (as++c::cs)) (elapsed as.length))
        (atSite (start (count as cs)) as.length) l r false := by
  have p := (initial s (as++c::cs)).after.change l r false
  have q := (initial s (as++c.flip l r::cs)).after
  rw [Bool.xor_false] at p
  have g := relative (cs:=c.flip l r::cs) (ds:=c::cs) s as rfl
  simp only [List.length_append,List.length_cons] at p q g
  funext i
  by_cases h : i<atSite (start (count as cs)) as.length
  · exact (q.2 i h).trans (p.2 i h).symm
  have e : atSite (start (count as cs)) as.length≤i := by omega
  rw [g _ e,edit,if_neg (by omega),if_neg (by omega)]
  simp

end Rule30.HiddenTile.Maple
