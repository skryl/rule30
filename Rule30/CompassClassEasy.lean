import Rule30.CompassClassScale

/-!
Classify the cases with a constant pass cutoff. A monochrome
rule emitting a multiple of three copies resets the phase shift
of every complete group from the next generation onward.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Class

open Triad
variable {T : Table} {a b p r : P} {k M n : Nat} {w : Word} {x : State}

def Exception (T : Table) (a b : P) :=
  Active a b ∧ T.rule a=[] ∧ T.move a≠0 ∧
    ∃ k r, T.rule b=List.replicate k r ∧ k%3≠0 ∧ (k=1 ∨ T.move b=0)

def Hard (T : Table) := ∃ a b, Exception T a b

theorem collapse (T : Table) (b r : P) (h : M%3=0) :
    shrink T b r M=shrink T b r 0 := by
  have y : (fun i => Trim.advance (T.move i) M)=(fun i => Trim.advance (T.move i) 0) := by
    funext i
    rw [period _ M,h]
  unfold shrink
  rw [y]

theorem blocked (v : Active a b) (e : T.rule a=[]) (g : T.rule b=List.replicate k r)
    (f : T.move b=0) (pos : 0<k) (d : 0<M) (r0 : M%3=0)
    (h : First T (p,stretch M w) n) : First (shrink T b r 0) (p,w) n := by
  induction n generalizing p M w with
  | zero =>
    rw [First] at h ⊢
    change (2:P)∈stretch M w at h
    simpa [stretch,Nat.ne_of_gt d] using h
  | succ n ih =>
    rw [First] at h ⊢
    have c := (safe d).mp h.1
    obtain ⟨y,z⟩ := group v e g (.inr f : M=1 ∨ T.move b=0) c p
    rw [collapse T b r r0] at y z
    have j := h.2
    rw [Triad.step,y,z] at j
    have q : M*k%3=0 := by rw [Nat.mul_mod,r0,Nat.zero_mul]
    exact ⟨c,ih (Nat.mul_pos d pos) q j⟩

theorem divided (v : Active a b) (e : T.rule a=[]) (g : T.rule b=List.replicate k r)
    (f : T.move b=0) (pos : 0<k) (r0 : k%3=0)
    (h : First T x n) : n≤3 := by
  cases n with
  | zero => omega
  | succ n =>
    rw [First] at h
    have z := (group v e g (.inl rfl) h.1 x.1).2
    rw [unit,Nat.one_mul] at z
    have j := h.2
    rw [Triad.step,z] at j
    have y := blocked v e g f pos pos r0 j
    have := fixed v rfl rfl y
    omega

theorem easyDelete (v : Active a b) (e : T.rule a=[]) (z : ¬Hard T) (h : First T x n) :
    n≤6 := by
  by_cases blank : T.rule b=[]
  · cases n with
    | zero => omega
    | succ n =>
      rw [First] at h
      have eq : (Triad.step T x).2.length=0 := by
        change (out T x.1 x.2).length=_
        rw [productSize v e h.1,blank];simp
      exact False.elim (h.2.nonempty (List.length_eq_zero_iff.mp eq))
  by_cases d : T.move a=0
  · by_cases f : T.move b=0
    · have := fixed v d f h;omega
    exact moving (flip v) f d blank h
  by_cases mix : Mixed (T.rule b)
  · have := repeated v e mix h;omega
  obtain ⟨k,r,g⟩ := plain mix
  have pos : 0<k := by
    have j := List.length_pos_iff.mpr blank
    rw [g,List.length_replicate] at j
    exact j
  by_cases f : T.move b=0
  · have zero : k%3=0 := Classical.byContradiction (fun t =>
      z ⟨a,b,v,e,d,k,r,g,t,.inr f⟩)
    have := divided v e g f pos zero h
    omega
  by_cases l : n<3
  · omega
  obtain ⟨m,rfl⟩ : ∃ m, n=m+3 := ⟨n-3,by omega⟩
  have sz := atMost v e f g h
  by_cases q : k=1
  · exact False.elim (z ⟨a,b,v,e,d,k,r,g,by omega,.inl q⟩)
  have eq2 : k=2 := by omega
  subst k
  have := Trim.paired v e f g h
  omega

theorem ordinary (z : ¬Hard T) (h : First T x n) : n≤12 := by
  have v : Active 0 1 := by unfold Active;decide
  by_cases a : T.rule 0=[]
  · have := easyDelete v a z h;omega
  by_cases b : T.rule 1=[]
  · have := easyDelete (flip v) b z h;omega
  exact Trim.productive a b h


open Plan (Target)
open CTS (initial next)
def language (t : Target) (w : List Bool) := Halts next t.marked (initial t.prog w)

theorem regular (t : Target) (h : t.prog.size=3) (z : ¬Hard (table t h)) :
    Regular (language t) := by
  let p := tint t h ⟨0,t.prog.positive⟩
  let T := table t h
  refine ⟨Controller 12,color.product (bounded 13).thrice,
    start T 12 p,read T 12,done 12,?_⟩
  intro w
  have y : view t h (t.start w)=encode p w := by
    rw [view,Target.start]
    simp only [Plan.erase_pack];rfl
  rw [entered,language,←t.source_start,t.reach_iff,allPasses t h,y]
  constructor
  · intro f
    obtain ⟨n,_,g⟩ := when f
    exact ⟨n,g⟩
  rintro ⟨n,k⟩
  obtain ⟨n,f⟩ := earliest k
  exact yes f (ordinary z f)

end Rule30.Rotor.Front.Pair.Compass.Class
