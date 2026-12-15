import Rule30.DoubleTapeProbeDuo

/-! A fixed stride changes X alone or Y alone as long as an
increment does not cross its field boundary. Every operation first
allows two full passes for the observer. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo
set_option Elab.async false

def observe (z : Memory) (k : Nat) := advance z (2*radix k)
def orient (s : Store) (b : Bool) := turn (observe s.mem (size s)) (size s) b
def motion (s : Store) (b : Bool) (u : Nat) := advance (orient s b) u

variable {z : Memory} {k n x y : Nat} {s : Store}

theorem observe.ready (h : Valid z) (k : Nat) :
    Valid (observe z k) ∧ pin (observe z k)=pin z ∧ value (observe z k) k=value z k := by
  refine ⟨h.after _,h.same _,?_⟩
  rw [observe,Nat.mul_comm,value,value,h.same,h.repeat]

theorem forward (h : Valid z) (p : pin z=true) (l : n≤radix k) :
    value (advance z n) k=
      if value z k+n<radix k then value z k+n else value z k+n-radix k := by
  have a := wait.lt z k
  rw [value,value,h.same,p,h.phase k n l]
  simp only [if_true,reflect]
  repeat first | omega | split

theorem backward (h : Valid z) (p : pin z=false) (l : n≤value z k) :
    value (advance z n) k=value z k-n := by
  have b := Nat.le_trans l (Nat.le_of_lt (value.lt z k))
  rw [value,p,if_neg (by decide)] at l
  rw [value,value,h.same,p,h.phase k n b,if_neg (Nat.not_lt_of_ge l)]
  rfl

theorem Holds.orient (h : Holds s x y) (b : Bool) :
    Valid (Duo.orient s b) ∧ pin (Duo.orient s b)=b ∧
    value (Duo.orient s b) (size s)=x+base s*y := by
  have a := observe.ready h.valid (size s)
  have r := a.1.turn (size s) b
  exact ⟨r.1,r.2.1,r.2.2.trans (a.2.2.trans h.total)⟩

theorem Holds.increase (h : Holds s x y) (u : Nat) (l : u≤capacity s) :
    let z := motion s true u
    Valid z ∧ pin z=true ∧ value z (size s)=
      (if x+base s*y+u<capacity s then x+base s*y+u else x+base s*y+u-capacity s) := by
  obtain ⟨g,p,v⟩ := h.orient true
  refine ⟨g.after _,(g.same _).trans p,?_⟩
  dsimp only [motion]
  rw [forward g p l,v,capacity]

theorem Holds.decrease (h : Holds s x y) (u : Nat) (l : u≤x+base s*y) :
    let z := motion s false u
    Valid z ∧ value z (size s)=x+base s*y-u := by
  obtain ⟨g,p,v⟩ := h.orient false
  refine ⟨g.after _,?_⟩
  dsimp only [motion]
  rw [backward g p (show u≤value (Duo.orient s false) (size s) by rw [v];exact l),v]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo
