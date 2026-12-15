import Rule30.WatchHeadCanalDockTimes

/-! One toggle for each input letter, with a fixed negative row
independent of all the values. Only the number of sites and
the additional zero padding affect the common displacement. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock
open Compass.Pulse (Word)

def Covered (s : Deck) (m : Nat) := ∀ j<m, Slot s (offset j) (address j)
def pin (n m i : Nat) : Int := -↑(time n m+offset i:Nat)

theorem unique {n m i j : Nat} (e : pin n m i=pin n m j) : i=j := by
  unfold pin at e
  rcases Nat.lt_trichotomy i j with h|h|h
  · have := later h;omega
  · exact h
  have := later h;omega

namespace Deck
variable (s : Deck) (n : Nat) (w : Word)

def toggle (x : Int) : Bool := (List.range w.length).any
  fun i => decide (offset i≤s.gap) && pin n w.length i==x && (w[i]?).getD false
def board (x : Int) := s.base (time n w.length) x ^^ s.toggle n w x

theorem changed (x : Int) :
    s.toggle n w x=true ↔
      ∃ i, i<w.length ∧ offset i≤s.gap ∧ x=pin n w.length i ∧ w[i]?=some true := by
  simp only [toggle,List.any_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨j,h,⟨q,g⟩,f⟩
    rw [List.getElem?_eq_getElem h] at f
    exact ⟨j,h,q,g.symm,(List.getElem?_eq_getElem h).trans (congrArg some f)⟩
  rintro ⟨j,l,p,rfl,h⟩
  exact ⟨j,l,⟨p,rfl⟩,by rw [h];rfl⟩

theorem plain (x : Int)
    (h : ∀ j, j<w.length → offset j≤s.gap → w[j]?=some true → x≠pin n w.length j) :
    s.board n w x=s.base (time n w.length) x := by
  have e : s.toggle n w x≠true := by
    intro e
    obtain ⟨j,f,l,r,g⟩ := (s.changed n w x).mp e
    exact h j f l g r
  rw [board,Bool.eq_false_iff.mpr e,Bool.xor_false]

theorem letter (j : Nat) (l : j<w.length) (p : offset j≤s.gap) :
    s.board n w (pin n w.length j)=(s.base (time n w.length) (pin n w.length j) ^^ w[j]) := by
  rw [board]
  have e : s.toggle n w (pin n w.length j)=true ↔ w[j]=true := by
    rw [changed]
    constructor
    · rintro ⟨i,a,_,g,f⟩
      have q := unique g
      subst i
      simpa [List.getElem?_eq_getElem l] using f
    exact fun g => ⟨j,l,p,rfl,by rw [List.getElem?_eq_getElem l,g]⟩
  congr 1
  exact Bool.eq_iff_iff.mpr e

theorem same (h : true∉w) : s.board n w=s.base (time n w.length) := by
  funext x
  exact s.plain n w x (fun _ _ _ g => False.elim (h (List.mem_of_getElem? g)))

def build : Frame s (time n w.length) where
  row := s.board n w
  even := by unfold time;omega
  west i hi := s.plain n w i (by intro j _ _ _;unfold pin;omega)
  east i hi := s.plain n w i (by intro j _ _ _;unfold pin;omega)

def sender := (s.build n w).sender (input n w)
def decode (v : Word) := Sync.recover (v.take (v.length-n))
def code := encode (s:=s) (fun v => time n (decode n v).length)
  (fun v => s.build n (decode n v))

theorem inverse : decode n (input n w)=w := by
  rw [decode,input,List.length_append,show (zeros n).length=n by simp [zeros],
    Nat.add_sub_cancel,List.take_left,recover]

theorem placed : (s.code n).row (input n w)=s.board n w := by
  rw [code,Dock.placed]
  change s.board n (decode n (input n w))=_
  rw [inverse]

theorem tuned {j : Nat} (k : Covered s w.length) (h : Grid.ready w j) (l : j<w.length) :
    Tune s (time n w.length) (s.board n w) (offset j) w[j] := by
  refine ⟨s.letter n w j l (k j l).bound,?_⟩
  intro x hx
  apply s.plain
  intro i _ _ p q
  obtain ⟨r,g⟩ := (Grid.occurs w).mp (List.mem_of_getElem? p)
  have e : r≤i := by
    by_cases a : r≤i
    · exact a
    rw [g.earlier (by omega : i<r)] at p
    contradiction
  have v := h r g
  by_cases a : i=j
  · subst i;unfold pin at q;omega
  have := later (by omega : j<i)
  unfold pin at q
  omega

end Deck
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock
