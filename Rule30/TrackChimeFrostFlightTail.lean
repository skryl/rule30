import Rule30.TrackChimeFrostFlightNext

/-! The first live flight stops strictly before the moving tail.
A generated empty tape is exactly a flight whose initial break
lands at the tail. No cyclic label is used in this comparison. -/
namespace Rule30.TrackChime.Frost.Flight
open HiddenTile.Ivy.Fifo (Word)
open Divider (origin Wire Train)
set_option Elab.async false
set_option maxHeartbeats 500000

open HiddenTile.Ivy.Fifo (line)

variable (p : CTS.Program) (w : Word)

def height (i : Nat) := 3*i+3*(line p w i).length
def tail (i : Nat) := depth (height p w i)

theorem period (i : Nat) : spacing p w i=2^height p w i := by
  rw [spacing,Drum.tail,unitAt,height,Nat.pow_add,Nat.pow_mul,Nat.mul_comm,Nat.pow_mul]

theorem advanceHeight (i : Nat) (h : line p w i≠[]) :
    height p w (i+1)=height p w i+3*(send p w i).length := by
  obtain ⟨b,v,e⟩ := List.exists_cons_of_ne_nil h
  rw [height,height,HiddenTile.Ivy.Fifo.tick,e,send,e]
  cases b <;> simp [HiddenTile.Ivy.Fifo.takeOne,Snap.app,HiddenTile.Ivy.Fifo.table] <;> omega

theorem earlier (i : Nat) (h : line p w i≠[]) : site p w i<tail p w i := by
  apply ordered
  obtain ⟨b,v,e⟩ := List.exists_cons_of_ne_nil h
  rw [order,height,e,List.length_cons]
  cases b <;> simp [Snap.depth] <;> omega

theorem endpoint (i : Nat) (h : line p w i=[]) : site p w i=tail p w i := by
  simp [site,tail,order,height,h,Snap.depth]

theorem empty (i : Nat) (k : Nat) (e : line p w i=[] → k%2=0) :
    flightTo (seed w) (tick p w i k) (tail p w i) ↔ line p w i=[] := by
  rw [reachedAt _ _ _ _ e]
  by_cases h : line p w i=[]
  · rw [endpoint _ _ _ h]
    exact ⟨fun _ => h,fun _ => Nat.le_refl _⟩
  exact ⟨fun g => (Nat.not_lt_of_ge g (earlier _ _ _ h)).elim,fun y => (h y).elim⟩

theorem meets (i k : Nat) (e : line p w i=[] → k%2=0) :
    breaks (seed w) (tick p w i k) (tail p w i) ↔ line p w i=[] := by
  rw [brokenAt _ _ _ _ e]
  exact ⟨fun f => by
    by_cases h : line p w i=[]
    · exact h
    exact (Nat.ne_of_lt (earlier _ _ _ h) f.symm).elim,fun h => (endpoint _ _ _ h).symm⟩

def atTail (i k : Nat) := breaks (seed w) (tick p w i (2*k)) (tail p w i)

theorem alarm (k : Nat) :
    (∃i,atTail p w i k) ↔ Halts CTS.next CTS.halted (CTS.initial p w) := by
  constructor
  · rintro ⟨i,h⟩
    exact ⟨i,(meets _ _ _ _ (fun _ => by omega)).mp h⟩
  rintro ⟨i,h⟩
  exact ⟨i,(meets _ _ _ _ (fun _ => by omega)).mpr h⟩

theorem repeatedArrival (cut : Nat) :
    (∃i k,cut≤tick p w i (2*k) ∧ atTail p w i k) ↔
      Halts CTS.next CTS.halted (CTS.initial p w) := by
  constructor
  · rintro ⟨i,k,_,a⟩
    exact (alarm p w k).mp ⟨i,a⟩
  intro g
  obtain ⟨i,h⟩ := (alarm p w cut).mpr g
  refine ⟨i,cut,?_,h⟩
  have a := restoredAge p w i (2*cut)
  have b := restoredAge p w i 0
  rw [due,period] at a
  rw [due,Nat.zero_mul] at b
  have := Nat.le_mul_of_pos_right (2*cut) (Nat.two_pow_pos (height p w i))
  omega

variable {n : Nat} (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem fromCounters (cut : Nat) :
    let v := Penta.Fixed.input q s
    (∃i k,cut≤tick Penta.Fixed.source v i (2*k) ∧ atTail Penta.Fixed.source v i k) ↔
      Halts (Two.step q) (Two.stopped q) s :=
  (repeatedArrival Penta.Fixed.source (Penta.Fixed.input q s) cut).trans (Penta.Fixed.correct q s)

end Rule30.TrackChime.Frost.Flight
