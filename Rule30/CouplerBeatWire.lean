import Rule30.CouplerBeatTravel

/-! Every receiver gets exactly the same first event up to a known
space-dependent delay. Receivers sample every tick, with no clock input. -/
namespace Rule30.Coupler.Beat
open Center.Reverse (word short crop)
open Center (word_bit driven)
set_option maxRecDepth 8192
set_option maxHeartbeats 460000
set_option Elab.async false

variable {x y : Row} {a b p i : Int} {n k m t : Nat}

theorem quietWest (h : Ready x a) (g : ∀k,¬Low x a k) (m t : Nat) :
    ¬Pair x (site a m-1) t := by
  rintro ⟨v,w,z⟩
  have d : site a m-1≤a-1 := by unfold site;omega
  have c : Through x a t := fun j _ => g j
  rw [wait h c (by omega : t-1<8*(t+1)) d] at w
  rw [wait h c (by omega : t<8*(t+1)) d] at z
  have q := highPair a m (t-1)
  rw [show t-1+1=t by omega] at q
  rcases q with e|e
  · rw [e] at w; contradiction
  rw [e] at z; contradiction

theorem westSource (h : Ready x a) (g : Pair x (site a m-1) t) :
    ∃k, FirstLow x a k ∧ hit k m+8≤t := by
  have d : ∃k,Low x a k := by
    apply Classical.byContradiction
    intro e
    exact quietWest h (fun k l => e ⟨k,l⟩) m t g
  obtain ⟨k,e⟩ := d
  obtain ⟨j,_,l⟩ := earlier e
  exact ⟨j,l,Nat.le_of_not_gt (fun r => (distant h l m).2 _ r g)⟩

theorem line (h : Ready x a) (m : Nat) :
    (∃t,Pair x (site a m-1) t) ↔ ∃k,Low x a k := by
  constructor
  · rintro ⟨_,e⟩
    obtain ⟨k,l,_⟩ := westSource h e
    exact ⟨_,l.1⟩
  rintro ⟨_,e⟩
  obtain ⟨j,_,l⟩ := earlier e
  exact ⟨_,(distant h l m).1⟩

theorem firstDistant (h : Ready x a) :
    FirstPair x (site a m-1) t ↔ ∃k,FirstLow x a k ∧ t=hit k m+8 := by
  constructor
  · intro e
    obtain ⟨k,l,d⟩ := westSource h e.1
    exact ⟨_,l,Nat.le_antisymm (Nat.le_of_not_gt (fun r => e.2 _ r (distant h l m).1)) d⟩
  rintro ⟨_,l,rfl⟩
  exact distant h l m

theorem westProtected (h : Ready x a) (g : Through x a k) (e : t<hit k m+8) :
    ¬Pair x (site a m-1) t := by
  intro q
  obtain ⟨j,d,r⟩ := westSource h q
  exact g _ (by unfold hit at *;omega) d.1

theorem aligned (h : Ready x a) (n : Nat) : Ready x (a-80*(n:Int)) := by
  intro i e
  rw [h _ (by omega)]
  exact same (by omega)

theorem transfer (h : Ready x a) (g : FirstLow x a k) (n : Nat) :
    FirstLow x (a-80*(n:Int)) (k+25*n) := by
  have q := distant h g (8*n)
  rw [show site a (8*n)=a-80*(n:Int) by unfold site;omega] at q
  obtain ⟨j,d,v⟩ := (exactTime (aligned h n)).mp q
  rw [show k+25*n=j by unfold hit at v;omega]
  exact d

theorem transferIff (h : Ready x a) (n : Nat) :
    FirstLow x (a-80*(n:Int)) m ↔ ∃k,FirstLow x a k ∧ m=k+25*n := by
  constructor
  · intro g
    have q := timed (aligned h n) g
    rw [show a-80*(n:Int)=site a (8*n) by unfold site;omega] at q
    obtain ⟨k,d,e⟩ := (firstDistant h).mp q
    exact ⟨_,d,by unfold hit at e;omega⟩
  rintro ⟨k,d,rfl⟩
  exact transfer h d n

end Rule30.Coupler.Beat
