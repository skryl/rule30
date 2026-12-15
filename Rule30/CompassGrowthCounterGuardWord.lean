import Rule30.CompassGrowthCounterGuardSlots

/-!
At a selected visit a fixed 011 detector has the same surrounding
ones for every program. Extending the word to the rightmost site
also excludes every earlier hit by finite propagation speed.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Guard

def detector (w : Nat) : Detector :=
  ⟨0,false::List.replicate w true,by simp⟩

theorem fires (w : Nat) (x : Row) :
    (detector w).fires x ↔ x 0=false ∧ ∀ j : Nat, 0<j → j≤w → x (↑j)=true := by
  constructor
  · intro h
    refine ⟨by simpa [detector] using h ⟨0,by simp [detector]⟩,?_⟩
    intro j l u
    cases j with
    | zero => omega
    | succ j => simpa [detector] using h ⟨j+1,by simp [detector];omega⟩
  rintro ⟨a,b⟩ ⟨j,l⟩
  simp [detector] at l
  cases j with
  | zero => simpa [detector] using a
  | succ j => simpa [detector] using b (j+1) (by omega) (by omega)

variable {k : Nat} (p : Program k) (c : State k) (n : Nat)

def extent := depth (slot p c n)
def deadline := 2^(height p c n)-1-start p c
def shift := deadline p c n-extent p c n
def plain := seed p c (shift p c n)
def flipped := altered p c (shift p c n) n

theorem far :
    4<extent p c n ∧ stamp p c n<shift p c n ∧
      shift p c n+extent p c n=deadline p c n ∧
      start p c+deadline p c n=2^(height p c n)-1 := by
  have b := room p c (Nat.le_refl n)
  have g := range p c n
  have a := (bounds (slot p c n)).1
  unfold shift deadline extent
  omega

theorem solid {i : Int} (l : 0≤i) (u : i≤(extent p c n:Int)) :
    run (plain p c n) (deadline p c n) i=true := by
  have h : slot p c n<height p c n := by unfold height;omega
  have b : extent p c n<depth (height p c n) := order h
  have z := far p c n
  rw [plain,moving,z.2.2.2]
  exact white _ (by omega) (by omega)

theorem quiet {r : Nat} (e : r<deadline p c n) :
    run (plain p c n) r (extent p c n)=false := by
  have z := far p c n
  rw [plain,moving]
  exact (Clock.one.after _).2 _ (by omega)

variable (a : address p c n=slot p c n) (d : branch (p (source p c n).pc)=true)
include a d

theorem impact :
    let t := deadline p c n
    (∀ r<t, ∀ j≥0, flipped p c n r j=run (plain p c n) r j) ∧
      Rightmost (flipped p c n t) (run (plain p c n) t) 0 := by
  have z := far p c n
  have f := response p c (shift p c n) n d (by omega)
  rw [a,show shift p c n+depth (slot p c n)=deadline p c n from z.2.2.1] at f
  exact f

theorem window {w : Nat} (r : w≤extent p c n) :
    let t := deadline p c n
    ¬(detector w).fires (run (plain p c n) t) ∧ (detector w).fires (flipped p c n t) := by
  obtain ⟨_,l,e⟩ := impact p c n a d
  have q := solid p c n (i:=0) (by omega) (by omega)
  rw [q] at l
  dsimp only
  rw [fires,fires,q]
  refine ⟨by simp, Bool.eq_false_iff.mpr l,?_⟩
  intro j h u
  rw [e _ (by omega)]
  exact solid p c n (by omega) (by omega)

theorem fixed :
    let t := deadline p c n
    ¬(detector 2).fires (run (plain p c n) t) ∧ (detector 2).fires (flipped p c n t) :=
  window p c n a d (by have := (far p c n).1;omega)

theorem guarded :
    let t := deadline p c n
    let z := detector (extent p c n)
    (∀ i<t, ¬z.fires (run (plain p c n) i) ∧ ¬z.fires (flipped p c n i)) ∧
      ¬z.fires (run (plain p c n) t) ∧ z.fires (flipped p c n t) := by
  refine ⟨?_,window p c n a d (Nat.le_refl _)⟩
  intro i l
  have h : 0<extent p c n := by have := (far p c n).1;omega
  have r := quiet p c n l
  have g := (impact p c n a d).1 i l (extent p c n) (by omega)
  rw [fires,fires]
  constructor
  · intro z
    have e := z.2 _ h (Nat.le_refl _)
    rw [r] at e
    contradiction
  intro z
  have e := z.2 _ h (Nat.le_refl _)
  rw [g,r] at e
  contradiction

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Guard
