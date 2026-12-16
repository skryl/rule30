import Rule30.FlareTrackCoincideEarlyBoard

/-! After one high in the 01 case, the gate sees uninterrupted low samples for every future frame on all three live inputs. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Coincide.Early
open Center (word_bit)
open Center.Reverse (word short crop)
open Center.Masks (pre pre_bit zeroes zeroes_bit full full_bit)
set_option Elab.async false
variable {x : Row} {m t i n z : Nat} {b : Bool}

variable {u d : Nat} {A B : Nat → Nat}

def pinCode (a b : Bool) (i : Nat) := if (a || b) then (if !a && i==4 then 2 else 0) else 7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7000000 in
private theorem trace (a b : Bool) (h : a || b) :
    (∀j : Fin 9,measured (seed a b) j.val≠7) ∧
    (∀i : Fin 5,measure (seed a b) (4+i.val)=pinCode a b i.val) ∧
    held.testBit (source (seed a b) 9%65536)=true := by
  cases a <;> cases b <;> first | contradiction | decide +kernel

theorem waiting (g : Locked x m) (k : Nat) : Locked (run x (11*k)) m := by
  induction k with
  | zero => exact g
  | succ k ih => rw [Nat.mul_succ,run_add];exact (forever ih).2

set_option maxRecDepth 10000 in
theorem live (m : Nat) (a b : Bool) (h : a || b) (i : Nat) :
    Armed (run (install m a b) (11*(4+i))) m ∧
    code (run (install m a b) (11*(4+i))) m=pinCode a b i := by
  obtain ⟨g,e,l⟩ := trace a b h
  have u : ∀j<9,measured (seed a b) j≠7 := fun i d => g ⟨i,d⟩
  by_cases t : i<5
  · have b' : ∀j<4+i,measured (seed a b) j≠7 := fun k d => u k (by omega)
    exact ⟨(standing (base a b) b' m).1,(codeAt (base a b) b' m).trans (e ⟨i,t⟩)⟩
  obtain ⟨r,p⟩ := standing (base a b) u m
  have y : Locked (run (install m a b) (11*9)) m := by
    refine ⟨r,?_⟩
    rw [present,run,install,Rounds.packed p]
    exact l
  have q := waiting y (i-5)
  rw [←run_add,show 11*9+11*(i-5)=11*(4+i) by omega] at q
  exact ⟨q.1,(forever q).1.trans (by simp [pinCode,h,show i≠4 by omega])⟩

theorem available (m : Nat) (a b : Bool) (h : a || b) (i : Nat) :
    openAt (install m a b) m i := by
  intro j _
  by_cases t : j<4
  · exact (standing (i:=j) (base a b) (fun k d => clean a b k (by omega)) m).1
  obtain ⟨k,u⟩ := Nat.exists_eq_add_of_le (show 4≤j by omega)
  rw [u]
  exact (live m a b h k).1

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Coincide.Early
