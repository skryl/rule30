import Rule30.CompassBellCrestLoomSecond

/-!
On h-bit operands all h digits really matter. Even a single
pair, with the same public layout on both sides of each
comparison, cannot be recognized by a finite-state test.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold.Loom
open Pulse (Word)
open Ring.Peak
open HiddenTile.Difference (detector)

theorem accepts {h : Nat} {xs : Data} (e : Within xs h) :
    Halts CTS.next target.marked (initial (seed h xs)) ↔ ¬Equal xs := by
  rw [←(valid h xs).eventually]
  refine ⟨fun g a => quiet (installed _) (flatScript a _) g,?_⟩
  intro g
  apply Classical.byContradiction
  intro no
  have q : Flat (script (seed h xs)) := by
    apply flatBefore (x:=board (seed h xs)) (v:=[])
    · rw [List.append_nil];exact installed _
    exact fun t _ a => no ⟨t,a⟩
  apply g
  intro p hp
  obtain ⟨m,n⟩ := e p hp
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases l : j<h
  · obtain ⟨u,v,rfl⟩ := List.append_of_mem hp
    obtain ⟨x,y,d,_⟩ := atSlot l u v p
    rw [d] at q
    exact q (probe p j) (by simp)
  have z (a : Nat) (r : a<2^h) : a.testBit j=false := by
    have f := Nat.testBit_mod_two_pow a h j
    rw [Nat.mod_eq_of_lt r,decide_eq_false l] at f
    exact f
  exact (z _ m).trans (z _ n).symm

theorem word (h m n : Nat) : seed h [(m,n)]=
    label h++emit (core h false true m)++emit (core h false false n)++S++
      emit (core h true true m)++emit (core h true false n)++P := by
  simp only [seed,tape,row,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    pair,sides,emitJoin,List.append_assoc]
  rfl

theorem nonregular {L : Word → Prop}
    (labels : ∀ h m n,m<2^h → n<2^h →
      (L (seed h [(m,n)]) ↔ Halts CTS.next target.marked (initial (seed h [(m,n)])))) :
    ¬Color.regular L := by
  rintro ⟨A,⟨count⟩,init,step,flag,ok⟩
  obtain ⟨f⟩ := Split.Grid.tableCount count init
  let c := f.pair f
  let h := c.size
  let move (w : Word) (s : A) := w.foldl step s
  let effects (m : Nat) :=
    (move (emit (core h false true m)),move (emit (core h true true m)))
  have p (m n : Nat) (l : m<c.size+1) (r : n<c.size+1) :
      L (seed h [(m,n)]) ↔ m≠n := by
    have g : c.size<2^h := Nat.lt_two_pow_self
    rw [labels h m n (by omega) (by omega),
      accepts (h:=h) (by simp [Within];omega)]
    simp [Equal]
  suffices c.size+1≤c.size by omega
  apply Triad.numbers (fun i => c.index (effects i)) _ _ (fun _ _ => c.below _)
  intro i j l r e
  have d := c.distinct _ _ e
  have a := congrArg Prod.fst d
  have b := congrArg Prod.snd d
  simp only [effects,move] at a b
  have z : (seed h [(i,j)]).foldl step init=(seed h [(j,j)]).foldl step init := by
    simp only [word,List.foldl_append]
    rw [congrFun a,congrFun b]
  apply Classical.byContradiction
  intro g
  have w := (ok _).mpr ((p i j l r).mpr g)
  rw [z] at w
  exact (p j j r r).mp ((ok _).mp w) rfl

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold.Loom
