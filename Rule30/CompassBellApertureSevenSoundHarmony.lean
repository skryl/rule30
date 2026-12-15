import Rule30.CompassBellApertureSevenSoundCountdown

/-! All brackets share a common period at one input length.
Each bracket uses a disjoint interval of multiplier bits. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Population
open Voices (Note)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)

def note (n d k : Nat) : Note := ⟨site n d,order n k,date n d k,false⟩
def keys (d : Nat) := List.range' (2^d+1) (2^d-1)
def part (n d : Nat) := (keys d).map (note n d)
def score (n : Nat) : Nat → List Note
  | 0 => []
  | d+1 => part n d++score n d

theorem key (d k : Nat) : k∈keys d ↔ 2^d<k ∧ k<top d := by
  rw [keys,List.mem_range',top,Nat.pow_succ]
  constructor
  · rintro ⟨i,l,rfl⟩;omega
  rintro ⟨g,h⟩
  exact ⟨k-2^d-1,by omega,by omega⟩

theorem notes {n d : Nat} {a : Note} :
    a∈part n d ↔ ∃k,2^d<k ∧ k<top d ∧ note n d k=a := by
  simp only [part,List.mem_map,key,and_assoc]

theorem level {n m : Nat} {a : Note} :
    a∈score n m ↔ ∃d,d<m ∧ a∈part n d := by
  induction m with
  | zero => simp [score]
  | succ m ih =>
    rw [score,List.mem_append,ih]
    constructor
    · rintro (l|⟨d,g,h⟩)
      · exact ⟨m,by omega,l⟩
      exact ⟨d,by omega,h⟩
    rintro ⟨d,g,h⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ g) with e|rfl
    · exact .inr ⟨d,e,h⟩
    exact .inl h

theorem samePart {n d : Nat} : Voices.Ready (part n d) := by
  constructor
  · intro a y
    obtain ⟨k,_,h,rfl⟩ := notes.mp y
    exact ⟨by change order _ _+4≤site n d;have := small n d k (Nat.le_of_lt h);unfold site;omega,
      valuation n d k h⟩
  rw [part,List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ (List.pairwise_lt_range' 1)
  intro k j hk hj l
  have w := small n d j (Nat.le_of_lt ((key d j).mp hj).2)
  change site n d-order n j-4<site n d-order n k-4
  unfold site order at *
  omega

theorem successive {n d e : Nat} {x y : Note}
    (h : e<d) (u : x∈part n d) (v : y∈part n e) : Voices.before x y := by
  obtain ⟨k,_,a,rfl⟩ := notes.mp u
  obtain ⟨j,b,g,rfl⟩ := notes.mp v
  have l := Nat.pow_le_pow_right (by decide : 0<2) h
  change site n e-order n j-4<site n d-order n k-4
  unfold site index commands order
  unfold top at *
  rw [Nat.pow_succ 2 e] at l ⊢
  rw [Nat.pow_succ 2 d] at a ⊢
  omega

theorem complete (n m : Nat) : Voices.Ready (score n m) := by
  induction m with
  | zero => simp [score,Voices.Ready]
  | succ m ih =>
    have e : Voices.Ready (part n m) := samePart
    rw [score]
    constructor
    · intro a h
      rcases List.mem_append.mp h with l|l
      · exact e.1 a l
      exact ih.1 a l
    refine List.pairwise_append.mpr ⟨e.2,ih.2,?_⟩
    intro a ha b hb
    obtain ⟨d,h,g⟩ := level.mp hb
    exact successive h ha g

def knob (c : Clock) (n : Nat) := Voices.dial c (score n (maxBracket n+1))

theorem low (c : Clock) (n d k : Nat) (l : d≤maxBracket n) (a : 2^d<k) (b : k<top d) :
    c.row (ForwardLoom.Lens.factor (knob c n)*date n d k) (c.tap (site n d))=false := by
  have u : note n d k∈score n (maxBracket n+1) :=
    level.mpr ⟨d,by omega,notes.mpr ⟨k,a,b,rfl⟩⟩
  have z := Voices.sound c (complete n (maxBracket n+1)) (note n d k) u
  simp only [note,ForwardLoom.Dial.read] at z
  rw [knob]
  exact z

end Rule30.Watched.Control.Seven.Edge.Sound.Population
