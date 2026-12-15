import Rule30.CompassBellCrestPotentialDepth

/-!
For each possible invariant residue, use only p² vertices. A single
height chosen from the table covers all input residues.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Potential.Law
open Plan (Target)

variable {p : Target} (a : Law p)

def pairs (p : Target) :=
  let l := List.finRange p.prog.size
  l.flatMap (fun q => l.map (fun r => (q,r)))

theorem included (e : p.Phase) : e∈List.finRange p.prog.size :=
  List.mem_iff_getElem.mpr ⟨e.val,by simp,by simp⟩

theorem listed (z : Edge p) : z∈pairs p :=
  List.mem_flatMap.mpr ⟨z.1,included _,List.mem_map.mpr ⟨z.2,included _,rfl⟩⟩

theorem pairCount (p : Target) : (pairs p).length=p.prog.size^2 := by
  have h (u v : List p.Phase) :
      (u.flatMap (fun q => v.map (fun r => (q,r)))).length=u.length*v.length := by
    induction u with
    | nil => simp
    | cons b u ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,ih,
        List.length_cons,Nat.succ_mul,Nat.add_comm]
  rw [pairs,h,List.length_finRange,Nat.pow_two]

def graph (e : p.Phase) : Graph (Edge p) where
  vertices := pairs p
  member := listed
  goal z := z.1==p.mark
  children := a.children e
  marked := ⟨(p.mark,p.mark),by simp⟩

def cap : List p.Phase → Nat
  | [] => 0
  | e::u => max (a.graph e).stop (cap u)

def height := a.cap (List.finRange p.prog.size)+1

theorem stops (e : p.Phase) : (a.graph e).stop<a.height := by
  have h (u : List p.Phase) (m : e∈u) : (a.graph e).stop≤a.cap u := by
    induction u with
    | nil => contradiction
    | cons b u ih =>
      rcases List.mem_cons.mp m with rfl|m
      · rw [cap];exact Nat.le_max_left _ _
      rw [cap];exact Nat.le_trans (ih m) (Nat.le_max_right _ _)
  exact Nat.lt_succ_of_le (h _ (included _))

theorem bound : a.height≤p.prog.size^2 := by
  have h (u : List p.Phase) : a.cap u<p.prog.size^2 := by
    induction u with
    | nil => exact Nat.pow_pos p.prog.positive
    | cons e u ih =>
      have q := (a.graph e).fixed.1
      change (a.graph e).stop<(pairs p).length at q
      rw [pairCount] at q
      rw [cap];omega
  exact h _

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Potential.Law
