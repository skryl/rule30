import Rule30.HiddenTileCurtainChain

/-!
Every nonempty word gives two strict comparisons. The second
reads the complemented word. All input signs are used literally
and no arithmetic on their values occurs during installation.
-/
namespace Rule30.HiddenTile.Curtain
open Restart (Bits gap)

abbrev Fields := List Bits

def value (w : Bits) : Int := (w.count true:Int)-w.count false
def pair (w : Bits) : List Query :=
  if w.isEmpty then [] else
    [⟨w,(w.length+1)/2⟩,⟨w.map (!·),(w.length+1)/2⟩]
def questions (rs : Fields) := rs.flatMap pair
def signed (fields : Bits → Fields) := code (fun w => questions (fields w))

theorem counts (w : Bits) :
    w.count true+w.count false=w.length ∧ (w.map (!·)).count true=w.count false := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons b w ih => cases b <;> simp [List.count_cons] <;> omega

theorem either (w : Bits) : (∃ a∈pair w, a.reports) ↔ value w≠0 := by
  by_cases e : w=[]
  · simp [e,pair,value]
  have h := counts w
  simp [pair,e,Query.reports,value]
  omega

theorem any (rs : Fields) :
    (∃ a∈questions rs, a.reports) ↔ ¬∀ v∈rs, value v=0 := by
  simp only [questions,List.mem_flatMap]
  constructor
  · rintro ⟨a,⟨v,h,k⟩,p⟩ e
    exact (either v).mp ⟨a,k,p⟩ (e v h)
  intro h
  apply Classical.byContradiction
  intro f
  apply h
  intro v hv
  apply Classical.byContradiction
  intro e
  obtain ⟨a,k,p⟩ := (either v).mpr e
  exact f ⟨a,⟨v,hv,k⟩,p⟩

theorem detects (fields : Bits → Fields) (w : Bits) :
    detector.eventually ((signed fields).row w) ↔ ¬∀ v∈fields w, value v=0 :=
  (correct _ _).trans (any _)

theorem cost (rs : Fields) :
    gap (width (questions rs))+duration (questions rs)≤127+55000*rs.flatten.length := by
  induction rs with
  | nil => change gap 6+0≤127+55000*0;decide
  | cons v rs ih =>
    rw [show questions (v::rs)=pair v++questions rs by rfl,List.flatten_cons,List.length_append]
    by_cases e : v=[]
    · simpa [e,pair] using ih
    have h : 0<v.length := by cases v <;> simp_all
    rw [pair,if_neg (by simp [e])]
    simp only [List.cons_append,List.nil_append]
    rw [width,duration,width,duration,List.length_map]
    dsimp only
    unfold time size budget gap at *
    omega

theorem space (fields : Bits → Fields) (w : Bits) :
    ((signed fields).data w).length≤519+220000*(fields w).flatten.length := by
  have h := cost (fields w)
  simp only [signed,code,Restart.install,List.length_ofFn,Restart.base,top]
  unfold gap at h
  omega

end Rule30.HiddenTile.Curtain
