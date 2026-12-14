import Rule30.CompassTritLoop

/-!
A finite prefix of mismatches can give any chosen input an initial
interval of increments. The later recurrent intervals use no such
space assumption.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Trit
open Gray (Words)
open Sweep (target label mismatch)

def room (n b : Nat) := ∀ i<b, mismatch n i=true

theorem safe {n b : Nat} (p : room n b) : b≤target n := by
  by_cases e : target n<b
  · have w := p _ e
    rw [Sweep.equal] at w
    contradiction
  omega

theorem remains {n b : Nat} (p : room n (b+1)) : room (step n) b := by
  intro i hi
  have h := safe p
  rw [Sweep.alters,p i (by omega),decide_eq_false (by omega),decide_eq_false (by omega)]
  rfl

theorem space {n b : Nat} (p : room n b) : free n b := by
  induction b generalizing n with
  | zero => intro i hi;omega
  | succ b ih =>
    intro i hi
    cases i with
    | zero => have := safe p;rw [Sweep.base];omega
    | succ i => exact ih (remains p) i (by omega)

def initialRank (d : Nat) (u : Words) := pads (pack (combine d u)) (base d)

theorem prepared {d : Nat} {u : Words} (h : u.y<base d) :
    valid (initialRank d u) ∧ registers d (initialRank d u)=u ∧
      free (initialRank d u) (base d) := by
  have a := unpack (combine d u)
  obtain ⟨b,c,e⟩ := spaced a.1 (base d)
  exact ⟨b,by rw [registers,initialRank,c,a.2,decodes h],space e⟩

theorem countdown {d : Nat} {u : Words} (h : u.y<base d) {i : Nat} (p : i≤u.y) :
    let n := label (initialRank d u) i
    0<target n ∧ registers d n=⟨u.x,u.y-i⟩ ∧
      ((registers d n).y=0 ↔ i=u.y) := by
  obtain ⟨v,e,g⟩ := prepared h
  have z := addsUp v g (show i≤base d by omega)
  have k : code (initialRank d u)=combine d u := by conv => rhs;rw [←e,registers,unique]
  have a : registers d (label (initialRank d u) i)=⟨u.x,u.y-i⟩ := by
    rw [registers,z,k]
    have q : combine d u+i=combine d ⟨u.x,u.y-i⟩ := by
      simp only [combine];omega
    rw [q,decodes (u:=⟨u.x,u.y-i⟩) (by dsimp;omega)]
  dsimp only
  rw [a]
  exact ⟨g _ (by omega),rfl,by dsimp;omega⟩

theorem restart {d : Nat} {u : Words} (h : u.y<base d) :
    registers d (label (initialRank d u) (u.y+1))=⟨u.x+1,base d-1⟩ := by
  have v := (forever (prepared h).1 u.y).1
  obtain ⟨a,b,_⟩ := countdown h (Nat.le_refl _)
  rw [Sweep.succ,(counterStep v d).2,run,decide_eq_false (by omega),if_neg (by decide),b]
  simp [advance]

end Rule30.Rotor.Front.Pair.Compass.Trit
