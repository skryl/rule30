import Rule30.PentaShadeService

namespace Rule30.Penta.Shade
open Rotor.Front.Pair.Compass.Queue (Panel)
open HiddenTile.Ivy.Fifo (Word line)
open Veil (Key R rank period base)
set_option Elab.async false
variable {w z v : Word} {k i j s m t n : Nat} {p : CTS.Program} {q : Panel}

/-- Every requested date of the right shape occurs as an actual
read. This only witnesses a property of the set of installations.
An installation itself takes a free pad and has no tag interpreter. -/
theorem realize (q : Panel) (u : Word) (d : w.length+u.length=k)
    (h : line p w k≠[]) (l : (line p w k).length=v.length) :
    ∃z : Word, z.length=v.length ∧ instant p q w (u++z) k=exposed k v ∧
      q.after (row q w (u++z)) (exposed k v) (q.tap (rank k))=voltage p w k := by
  let z := xor (line p w k) v
  have a : z.length=(line p w k).length := xorLength l
  have e := (permutation q u d h a.symm v l).mpr rfl
  refine ⟨z,a.trans l,e,?_⟩
  rw [←e]
  exact source q (u++z) h

/-- Even seeing the command number and the true absolute read
time, no function replaces the raw voltage on both input families. -/
theorem notByTime (q : Panel) {w' : Word} (a : w.length≤k) (b : w'.length≤k)
    (h : line p w k≠[]) (g : line p w' k≠[])
    (l : (line p w k).length=(line p w' k).length)
    (opp : voltage p w k≠voltage p w' k)
    (f : Nat → Nat → Bool) :
    ¬∀x : Word, x=w ∨ x=w' → ∀z, f k (instant p q x z k)=voltage p x k := by
  have u : w.length+(List.replicate (k-w.length) false).length=k := by
    rw [List.length_replicate];omega

  have v : w'.length+(List.replicate (k-w'.length) false).length=k := by
    rw [List.length_replicate];omega
  obtain ⟨z,_,e,_⟩ := realize q _ u h l
  obtain ⟨z',_,e',_⟩ := realize q _ v g (v:=line p w' k) rfl
  intro all
  have s := all _ (Or.inl rfl) (List.replicate (k-w.length) false++z)
  have t := all _ (Or.inr rfl) (List.replicate (k-w'.length) false++z')
  rw [e] at s
  rw [e'] at t
  exact opp (s.symm.trans t)


end Rule30.Penta.Shade
