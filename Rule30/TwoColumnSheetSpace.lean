import Rule30.TwoColumnSheetDate

/-!
With F free labels, all jobs together have at most B² C^F
witnesses, where C is the number of choices at one instruction.
Enumerating these witnesses is only needed in the proof.
-/
namespace Rule30.Two.Column.Path.Sheet
open Reach
open Ray (Table Label State)
variable {m : Nat} {p : Table m} {s : State m} {h b i j d n t : Nat}
open Paths (Path Atom Place beginAt)
variable {q : Label m} {free : Mask m} {w : Path m}

def merge (p r : Table m) (free : Mask m) : Table m :=
  fun i => if free i then r i else p i

theorem change {r : Table m} (a : First.verdict r s w=true) (g : allow p free s.pc w=true) :
    First.verdict (merge p r free) s w=true := by
  simp only [First.verdict,Paths.valid,Paths.check,Pool.split_tests,Bool.and_eq_true] at a ⊢
  refine ⟨a.1,⟨?_,a.2.1.2⟩,a.2.2⟩
  apply List.all_eq_true.mpr
  intro t l
  have z := List.all_eq_true.mp a.2.1.1 _ l
  have v := List.all_eq_true.mp g _ l
  cases t with
  | entry i e =>
    cases f : free i <;>
      simp [use,merge,Pool.tableOnly,Paths.lookup,f] at v z ⊢ <;> assumption
  | terminal i =>
    cases f : free i <;> simp [use,merge,Pool.tableOnly,f] at v z ⊢ <;> assumption
  | _ => rfl

theorem variants (p : Table m) (L : List (Label m)) :
    ∃ T : List (Table m), T.length=Pool.choices m^L.length ∧
      ∀ r, (∀ q, q∉L → r q=p q) → r∈T := by
  induction L with
  | nil =>
    refine ⟨[p],by simp,fun r g => List.mem_singleton.mpr ?_⟩
    exact funext (fun q => g q (by simp))
  | cons i L ih =>
    obtain ⟨T,t,v⟩ := ih
    let set := fun (r : Table m) a j => if j=i then a else r j
    refine ⟨Pool.cross T (Pool.catalog m) set,?_,?_⟩
    · rw [Pool.cross_len,t,Pool.count,List.length_cons,Nat.pow_succ]
    intro r h
    have b : set r (p i)∈T := v _ (by
      intro q e
      by_cases l : q=i
      · simp [set,l]
      simp [set,l,h q (by simp [l,e])])
    have f : set (set r (p i)) (r i)=r := by
      funext j
      by_cases l : j=i <;> simp [set,l]
    exact f ▸ Pool.cross_mem set b (Pool.complete (r i))

def allJobs (p : Table m) (free : Mask m) (q : Label m) (b h : Nat) :=
  ((First.through q h).filter (allowed q b)).filter (allow p free q)

def choices (free : Mask m) := Pool.choices m^((Paths.labels m).filter free).length

theorem total (p : Table m) (free : Mask m) (q : Label m) (b h : Nat) :
    (allJobs p free q b h).length≤choices free*(b*b) := by
  obtain ⟨T,v,g⟩ := variants p ((Paths.labels m).filter free)
  let inputs := Pool.cross (List.range b) (List.range b) (Config.mk q)
  let paths := Pool.cross T inputs fun r s => (Paths.history r s h).takeWhile First.moving
  have l : paths.length=choices free*(b*b) := by
    simp [paths,inputs,Pool.cross_len,choices,v]
  rw [←l]
  apply Pool.length_le (List.Pairwise.filter _ (List.Pairwise.filter _ (First.through_distinct _ _)))
  intro w e
  obtain ⟨u,z⟩ := List.mem_filter.mp e
  obtain ⟨r,a⟩ := List.mem_filter.mp u
  obtain ⟨j,d,f⟩ := First.through_mem.mp r
  obtain ⟨x,i,y,k,b0⟩ := allowed_iff.mp a
  let s : State m := ⟨q,x,y⟩
  obtain ⟨p',c⟩ := First.Resident.accepted_by (s:=s) f b0
  have t := change c z
  obtain ⟨e,w0⟩ := (First.verdict_iff _ _ _).mp t
  rw [(First.member f).1] at e w0
  have b1 : merge p p' free∈T := g _ (by
    intro q l
    have a0 : free q≠true := fun a => l (List.mem_filter.mpr ⟨Pool.label_mem q,a⟩)
    simp [merge,a0])
  have l0 : s∈inputs := Pool.cross_mem _ (List.mem_range.mpr i) (List.mem_range.mpr k)
  rw [← (First.cut _ _ w0 d).trans e.symm]
  exact Pool.cross_mem _ b1 l0

end Rule30.Two.Column.Path.Sheet
