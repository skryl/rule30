import Rule30.WatchHeadCanalSync

/-! Toggle one independently addressed site per true input.
Every position is specified uniformly in the index and the
length, without reading any word values. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sync
open Compass.Pulse (Word)


def field := Latch.translate 27 Edge.source
def point (m i : Nat) : Int := -↑(time m i)
def toggle (w : Word) (x : Int) : Bool := (List.range w.length).any
  fun i => point w.length i==x && (w[i]?).getD false
def board (w : Word) (x : Int) := field x ^^ toggle w x

theorem unique {m i j : Nat} (e : point m i=point m j) : i=j := by
  unfold point at e
  rcases Nat.lt_trichotomy i j with h|h|h
  · have := later m h;omega
  · exact h
  have := later m h;omega

theorem changed (w : Word) (x : Int) :
    toggle w x=true ↔ ∃ j, j<w.length ∧ x=point w.length j ∧ w[j]?=some true := by
  simp only [toggle,List.any_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨j,h,g,f⟩
    rw [List.getElem?_eq_getElem h] at f
    exact ⟨j,h,g.symm,(List.getElem?_eq_getElem h).trans (congrArg some f)⟩
  rintro ⟨j,l,rfl,h⟩
  exact ⟨j,l,rfl,by rw [h];rfl⟩

theorem plain (w : Word) (x : Int)
    (h : ∀ j, j<w.length → x≠point w.length j) : board w x=field x := by
  have e : toggle w x≠true := by
    intro e
    obtain ⟨j,f,r,_⟩ := (changed w x).mp e
    exact h j f r
  rw [board,Bool.eq_false_iff.mpr e,Bool.xor_false]

theorem letter (w : Word) (j : Nat) (l : j<w.length) : board w (point w.length j)=
    (field (point w.length j) ^^ w[j]) := by
  rw [board]
  have e : toggle w (point w.length j)=true ↔ w[j]=true := by
    rw [changed]
    constructor
    · rintro ⟨i,a,g,p⟩
      have q := unique g
      subst i
      simpa [List.getElem?_eq_getElem l] using p
    exact fun g => ⟨j,l,rfl,by rw [List.getElem?_eq_getElem l,g]⟩
  congr 1
  exact Bool.eq_iff_iff.mpr e

variable {w : Word} {i : Nat}

theorem same (h : true∉w) : board w=field := by
  funext x
  have e : toggle w x≠true := by
    intro e
    obtain ⟨_,_,_,q⟩ := (changed w x).mp e
    exact h (List.mem_of_getElem? q)
  rw [board,Bool.eq_false_iff.mpr e,Bool.xor_false]

theorem edge (h : Grid.First w i) : Rightmost (board w) field (point w.length i) := by
  constructor
  · rw [board,(changed _ _).mpr ⟨i,h.hit.2,rfl,h.hit.1⟩]
    cases field (point w.length i) <;> decide
  intro x hx
  have e : toggle w x≠true := by
    intro g
    obtain ⟨j,_,rfl,p⟩ := (changed w x).mp g
    have f : j<i := by
      by_cases f : j<i
      · exact f
      have := order w.length (by omega : i≤j)
      unfold point at hx
      omega
    rw [h.earlier f] at p
    contradiction
  rw [board,Bool.eq_false_iff.mpr e,Bool.xor_false]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sync
