import Rule30.CompassBellCrestFoldCost
import Rule30.CompassBellCrestGridSeparate

/-!
Even one pair defeats every finite-state test of the binary
input. This still holds on every sublanguage where the two
tallies have d common trailing zeroes, for any d.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold
open Pulse (Word)
open Ring.Peak
open Split (copies)

theorem repeated (k : Nat) (b : Bool) (u : Word) :
    mirror (List.replicate k b++u)=
      copies (symbol b) k++mirror u++copies (symbol (!b)) k := by
  have e (w : Word) (n : Nat) : copies w n++w=copies w (n+1) := by
    induction n with
    | zero => simp [copies]
    | succ n ih => rw [copies,List.append_assoc,ih];rfl
  induction k with
  | zero => simp [copies]
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,mirror,ih,copies]
    simp only [List.append_assoc,e]

theorem word (m n : Nat) : seed [(m,n)]=
    copies U m++(copies D n++S++copies U n)++copies D m++P := by
  have g : seed [(m,n)]=mirror (Rise.pair m n)++P := by
    rw [seed,paper,frame,List.flatMap_cons,List.flatMap_nil,List.append_nil];rfl
  rw [g,Rise.pair,repeated,←List.append_nil (List.replicate n false),repeated]
  rfl

def scaled (d m n : Nat) : Data := [(2^d*m,2^d*n)]

theorem nonregular (d : Nat) {L : Word → Prop}
    (labels : ∀ m n,L (seed (scaled d m n)) ↔ ¬Equal (scaled d m n)) :
    ¬Color.regular L := by
  rintro ⟨A,⟨count⟩,init,step,flag,ok⟩
  obtain ⟨f⟩ := Split.Grid.tableCount count init
  let c := f.pair f
  let move (w : Word) (s : A) := w.foldl step s
  let effects (m : Nat) := (move (copies U (2^d*m)),move (copies D (2^d*m)))
  have distinct (m n : Nat) (l : m<n) (e : effects m=effects n) : False := by
    have h : (seed (scaled d m n)).foldl step init=(seed (scaled d n n)).foldl step init := by
      have p := congrArg Prod.fst e
      have q := congrArg Prod.snd e
      simp only [effects,move] at p q
      simp only [scaled,word,List.foldl_append]
      rw [congrFun p,congrFun q]
    have z : ¬Equal (scaled d m n) := fun g =>
      Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_left l (Nat.two_pow_pos _))
        (g (2^d*m,2^d*n) (by simp [scaled]))
    have u := (ok _).mpr ((labels m n).mpr z)
    rw [h] at u
    exact (labels n n).mp ((ok _).mp u) (by simp [Equal,scaled])
  suffices c.size+1≤c.size by omega
  apply Triad.numbers (fun i => c.index (effects i)) _ _ (fun _ _ => c.below _)
  intro i j _ _ e
  have r := c.distinct _ _ e
  rcases Nat.lt_trichotomy i j with l|l|l
  · exact False.elim (distinct _ _ l r)
  · exact l
  exact False.elim (distinct _ _ l r.symm)

theorem sourceNonregular :
    ¬Color.regular (fun w => Halts CTS.next target.marked (initial w)) :=
  nonregular 0 (fun _ _ => accepts _)

theorem physicalNonregular :
    ¬Color.regular (fun w => HiddenTile.Difference.detector.eventually (code.row w)) :=
  nonregular 0 (fun _ _ => (eventually _).trans (accepts _))

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold
