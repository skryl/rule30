import Rule30.PentaInputLine

/-! The external transport has one bit per site. A bit advances
one place east per tick up to site 179. There the bit is held
through the next receiver opportunity and cleared one tick later. -/
namespace Rule30.Penta.Slant.Difference.Input.Line
set_option Elab.async false

def push (l : Line) (a : Bits) (t : Nat) (i : Int) :=
  let j := l.index t
  decide (t=l.send j ∧ i=l.source j) && a j

def wire (l : Line) (a : Bits) : Film
  | 0 => fun _ => false
  | t+1 => fun i =>
    l.push a (t+1) i ||
    (decide (i≤179) && wire l a t (i-1)) ||
    (decide (i=179 ∧ t%442≠0) && wire l a t 179)

def receive (l : Line) (a : Bits) : Bits := fun n => l.wire a (442*(n+1)) 179
def board (l : Line) (a : Bits) := stationary.drive (l.receive a)

variable (l : Line) (a : Bits)

theorem pushes (t : Nat) (i : Int) :
    l.push a t i=true ↔ ∃k,a k=true ∧ t=l.send k ∧ i=l.source k := by
  simp only [push,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨e,b⟩
    exact ⟨_,b,e⟩
  rintro ⟨k,b,rfl,rfl⟩
  rw [l.back];exact ⟨⟨rfl,rfl⟩,b⟩

theorem carries (t : Nat) (i : Int) :
    l.wire a t i=true ↔ ∃k,a k=true ∧ l.Live k t i := by
  induction t generalizing i with
  | zero =>
    simp [wire,Live,send]
  | succ t ih =>
    simp only [wire,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,l.pushes,ih,l.right]
    constructor
    · rintro ((⟨k,b,e⟩|⟨g,k,b,u⟩)|⟨⟨g,d⟩,k,b,u⟩)
      · exact ⟨k,b,Or.inl e⟩
      · exact ⟨k,b,Or.inr (Or.inl ⟨g,u⟩)⟩
      exact ⟨k,b,Or.inr (Or.inr ⟨g,d,u⟩)⟩
    rintro ⟨k,b,e|⟨g,u⟩|⟨g,d,u⟩⟩
    · exact Or.inl (Or.inl ⟨k,b,e⟩)
    · exact Or.inl (Or.inr ⟨g,k,b,u⟩)
    exact Or.inr ⟨⟨g,d⟩,k,b,u⟩

theorem literal {k t : Nat} {i : Int} (h : l.Live k t i) :
    l.wire a t i=a k := by
  apply Bool.eq_iff_iff.mpr
  rw [l.carries]
  constructor
  · rintro ⟨j,b,g⟩
    rwa [l.onePlace g h] at b
  exact fun b => ⟨k,b,h⟩

theorem atPin (k : Nat) : l.receive a (l.slot k)=a k :=
  l.literal a ((l.bySlot _ _).mpr rfl)

theorem fresh (n : Nat) :
    l.receive a n=true ↔ ∃k,a k=true ∧ n=l.slot k := by
  simp only [receive,l.carries,l.bySlot]

theorem contact (k : Nat) : l.board a (l.admit k) 179=a k := by
  have h := stationary.pinAt (l.receive a) (l.slot k)
  rw [l.atPin,(fixedSite _).1,(fixedSite _).2.1] at h
  exact h

theorem delivered : alarm (l.board a) ↔ ∃k,a k=true := by
  rw [board,Plan.exact]
  constructor
  · rintro ⟨n,b⟩
    obtain ⟨k,e,_⟩ := (l.fresh a n).mp b
    exact ⟨k,e⟩
  rintro ⟨k,e⟩
  exact ⟨_,(l.atPin a k).trans e⟩

theorem timing {k : Nat} (h : firstHigh a k) :
    firstEnd (l.board a) (l.admit k+1224) := by
  have d : firstHigh (l.receive a) (l.slot k) := by
    refine ⟨(l.atPin a k).trans h.1,?_⟩
    intro n b
    cases e : l.receive a n
    · rfl
    obtain ⟨j,w,f⟩ := (l.fresh a n).mp e
    have c : j<k := by
      by_cases u : j=k
      · subst j;omega
      by_cases z : k<j
      · have := l.train z;omega
      omega
    rw [h.2 _ c] at w;contradiction
  exact (stationary.time _ _).mpr ⟨_,d,(fixedSite _).2.2.symm⟩

end Rule30.Penta.Slant.Difference.Input.Line
