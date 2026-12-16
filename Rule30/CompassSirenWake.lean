import Rule30.CompassSirenPhysical

/-!
At an ordinary Queue strobe, the high on ray −2 emits a pair of
adjacent highs moving west one site per tick. The first missing
high is exactly the nearest lower high on the strobe row. We prove
this by following the leading edge in Rule 30, including what
happens if a single site of the blank interval is changed.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Siren.Wake

open Ruler (frame)
open Queue (panel)

private theorem update (x : Row) (t : Nat) (r : Int) :
    frame x (t+1) r=localRule (frame x t r) (frame x t (r+1)) (frame x t (r+2)) := by
  rw [frame,run,Rule30.step,frame,frame,frame]
  congr 2 <;> omega

theorem prior (x : Row) (t : Nat) (r : Int)
    (z : ∀ i, r<i → i≤r+2*↑t → x i=false) : frame x t r=x r := by
  induction t generalizing r with
  | zero => rw [Ruler.origin]
  | succ t ih =>
    rw [update,ih r (fun i a b => z i a (by omega)),
      ih (r+1) (fun i a b => z i (by omega) (by omega)),
      ih (r+2) (fun i a b => z i (by omega) (by omega)),
      z (r+1) (by omega) (by omega),z (r+2) (by omega) (by omega)]
    simp [localRule]

theorem arrive (x : Row) (b : Int) (h : x b=true) (u : Nat) (r : Int)
    (a : r+2*↑u<b) (d : b≤r+2*↑(u+1:Nat))
    (z : ∀ i, r<i → i<b → x i=false) :
    frame x (u+1) r=(!x r) := by
  induction u generalizing r with
  | zero =>
    rw [update,Ruler.origin]
    rcases (show r+1=b ∨ r+2=b by omega) with g|g <;> rw [g,h] <;> simp [localRule]
  | succ u ih =>
    have v := ih (r+2) (by omega) (by omega) (fun i l q => z i (by omega) q)
    rw [z (r+2) (by omega) (by omega),Bool.not_false] at v
    rw [update,prior _ _ r (fun i l q => z i l (by omega)),v]
    simp [localRule]

/-- Read in pairs, right cell first. The zeroth read is the source. -/
def pulse (x : Row) (d : Nat) := frame x ((d+1)/2) (-2-↑d)

theorem west (x : Row) (t u : Nat) (h : 0<u) :
    pulse (frame x t) (2*u-1)=run x (t+u) (↑t-2-↑u+1) ∧
    pulse (frame x t) (2*u)=run x (t+u) (↑t-2-↑u) := by
  simp only [pulse,show (2*u-1+1)/2=u by omega,show (2*u+1)/2=u by omega,
    ←Ruler.add]
  simp only [frame]
  constructor <;> congr 1 <;> omega

theorem leading {x : Row} (h : x (-2)=true) {d : Nat} (a : 0<d)
    (z : ∀ i, -2-(d:Int)<i → i< -2 → x i=false) :
    pulse x d=(!x (-2-↑d)) := by
  rw [pulse,show (d+1)/2=(d+1)/2-1+1 by omega]
  exact arrive x _ h _ _ (by omega) (by omega) z

def Cut (x : Row) (d : Nat) : Prop := pulse x d=false ∧ ∀ k<d, pulse x k=true

theorem Cut.unique {x : Row} {d e : Nat} (a : Cut x d) (b : Cut x e) : d=e := by
  by_cases h : d<e
  · have := b.2 d h;rw [a.1] at this;contradiction
  by_cases g : e<d
  · have := a.2 e g;rw [b.1] at this;contradiction
  omega

theorem edge {x : Row} {d : Nat} (h : x (-2)=true) (a : 0<d)
    (z : ∀ i, -2-(d:Int)<i → i< -2 → x i=false) (e : x (-2-↑d)=true) :
    Cut x d := by
  refine ⟨by rw [leading h a z,e];rfl,?_⟩
  intro k hk
  by_cases q : k=0
  · rw [q];simpa only [pulse,show (0+1)/2=0 by decide,Ruler.origin,Int.natCast_zero,
      Int.sub_zero] using h
  rw [leading h (by omega) (fun i l b => z i (by omega) b),
    z (-2-↑k) (by omega) (by omega)]
  rfl

def edit (x : Row) (d : Nat) : Row := fun i => if i= -2-↑d then !x i else x i

theorem intervene {x : Row} {d : Nat} (h : x (-2)=true)
    (z : ∀ i, -2-(d:Int)<i → i< -2 → x i=false) {k : Nat} (l : 0<k) (u : k<d) :
    pulse x k=true ∧ Cut (edit x k) k := by
  have b := z (-2-↑k) (by omega) (by omega)
  refine ⟨by rw [leading h l (fun i lo hi => z i (by omega) hi),b];rfl,
    edge (by rw [edit,if_neg (by omega),h]) l ?_ (by simp [edit,b])⟩
  intro i lo hi
  rw [edit,if_neg (by omega),z i (by omega) hi]

variable {p : CTS.Program} {x y : Row} {j k : Nat}

theorem streak (h : (panel p).touch x j) : Cut x ((panel p).distance j) := by
  have a := ((panel p).blank ..).mp h.1
  have b := (panel p).geometry j
  have e : -2-(↑((panel p).distance j):Int)=(panel p).tap j := b.2.1
  exact edge a.1 b.1 (by rw [e];exact a.2) (by rw [e];exact h.2)

/-- Compare only through the old first cut, even for a new record. -/
def Longer (x y : Row) := ∃ d, Cut x d ∧ ∀ k≤d, pulse y k=true

theorem compare {u v : Row} {d e : Nat} (a : Cut u d) (b : Cut v e) :
    Longer u v ↔ d<e := by
  constructor
  · rintro ⟨r,h,z⟩
    cases a.unique h
    by_cases f : d<e
    · exact f
    have := z e (by omega)
    rw [b.1] at this
    contradiction
  intro f
  exact ⟨d,a,fun k g => b.2 k (by omega)⟩

theorem longer (a : (panel p).touch x j) (b : (panel p).touch y k) :
    Longer x y ↔ j<k := by
  have u := (panel p).geometry j
  have v := (panel p).geometry k
  rw [compare (streak a) (streak b)]
  constructor
  · intro l
    by_cases f : j=k
    · subst j;omega
    by_cases s : k<j
    · have := (panel p).decreasing s;omega
    omega
  intro hi
  have := (panel p).decreasing hi
  omega

end Rule30.Rotor.Front.Pair.Compass.Siren.Wake
