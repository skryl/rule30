import Rule30.PentaTollSwiftBootSparseCone
import Rule30.PentaTollSwiftBootSoloOrder

/-! For the physically expanding unary queue, a uniform bound on
the number of eastern highs suffices. A new finite input may be
used for each experiment. The conclusion uses a single finite
input for the whole infinite queue. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Sparse.Counter
open Solo Solo.Grow
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

def tail (s : List Nat) := Sparse.patch Preload.zeros s
def install (p : Profile) (s : List Nat) := p.raw false (tail s)
def radius (m n : Nat) := 69537*Grow.cut m n

theorem right (p : Profile) (s : List Nat) (i : Int) (l : 220<i) :
    install p s i=decide ((i-221).toNat∈s) := by
  rw [install,Profile.raw,p.installed,Attach.encode,Attach.row,if_neg (by omega),Loop.row,
    if_neg (by omega),if_neg (by omega)]
  simpa [tail,Period.read,Preload.zeros] using Sparse.bit Preload.zeros s (i-221).toNat

theorem agree (p : Profile) (u v : List Nat) (r : Nat) (h : ∀i,i<r → (i∈u ↔ i∈v)) :
    ∀i : Int,i<221+↑r → install p u i=install p v i := by
  intro i l
  by_cases a : i<220
  · exact p.western false false (tail u) (tail v) 0 0 i a
  by_cases t : i=220
  · rw [t];exact (p.start false _).trans (p.start false _).symm
  rw [right _ _ i (by omega),right _ _ i (by omega),decide_eq_decide.mpr (h _ (by omega))]

def check (p : Profile) (m : Nat) (s : List Nat) (n : Nat) := Trial p (tail s) m n

theorem down (p : Profile) (m : Nat) : Down (check p m) := by
  intro s j k l a
  rw [check,trial_iff] at a ⊢
  intro i t u
  exact a i t (by have := monotone m l;omega)

theorem localTest (p : Profile) (m : Nat) : Scope (check p m) (radius m) := by
  intro n u v h
  have a (k : Nat) (l : k<n) :
      Round (install p u) m k ↔ Round (install p v) m k := by
    have z := monotone m (show k+1≤n by omega)
    rw [Grow.cut] at z
    rw [Round,Round,Grow.agree (u:=seen (install p u)) (v:=seen (install p v))
      (Grow.cut m k) (m+k+1) (fun j _ t=>upper (agree p u v _ h) (69537*j) 220 (by unfold radius;omega))]
  rw [check,check,trial_iff,trial_iff,(generations (live _ _ _) m n).1,(generations (live _ _ _) m n).1]
  exact ⟨fun g k l=>(a k l).mp (g k l),fun g k l=>(a k l).mpr (g k l)⟩

theorem one (p : Profile) (m b : Nat) :
    (∀n,Finite (check p m) (radius m) b n) ↔
    ∃s : List Nat,s.length≤b ∧
      ∀j,(pending (install p s) (Grow.word m) j).head?=some (seen (install p s) j) := by
  rw [(localTest p m).one (down p m)]
  constructor
  · rintro ⟨s,l,h⟩
    refine ⟨s,l,?_⟩
    intro j
    have a := (trial_iff _ _ _ _).mp (h (j+1))
    exact a j (by omega) (by have := unbounded m (j+1);omega)
  rintro ⟨s,l,h⟩
  exact ⟨s,l,fun _=>(trial_iff _ _ _ _).mpr (fun j _ _=>h j)⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Sparse.Counter
