import Rule30.CompassQueueFlareGate

/-!
One fixed column and two consecutive ticks suffice for every armed
Flare receiver. The waiting column never reads 00. A released wave
forces 00, first completed one tick before the spatial word 0011.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Column
open Center (word_bit)
open Center.Reverse (word short)

/-- Only the current and previous bit at site two are needed.
The argument t is the first of the two ticks. -/
def pair (x : Row) (t : Nat) :=
  run x t 2 = false ∧ run x (t+1) 2 = false

def detects (x : Row) := ∃ t,pair x t
def initialPair (x : Row) (t : Nat) := pair x t ∧ ∀ s<t, ¬pair x s

def idle (z : Int) := bit (z+2)

variable {x : Row} {n k t : Nat}

theorem uninterrupted {z : Int} (h : z%13=12) : idle z=true ∨ idle (z+39)=true := by
  have valid : ∀ i : Fin 11,
      let j : Int := 12+13*↑i.val
      idle j=true ∨ idle (j+39)=true := by decide +kernel
  let i : Fin 11 := ⟨(z%143).toNat/13,by omega⟩
  have r : z%143=12+13*(i.val:Int) := by dsimp [i];omega
  have u := valid i
  dsimp only [idle] at *
  rwa [same (i:=z+2) (j:=12+13*↑i.val+2) (by omega),
    same (i:=z+39+2) (j:=12+13*↑i.val+39+2) (by omega)]

def offset (n t : Nat) : Int := 47-site n+39*↑t

theorem waiting (h : Armed x (site n)) (b : ∀ j≤t/11,¬release x (site n) j) :
    run x t 2 = idle (offset n t) := by
  have u := ((h.hold b).prefix (t%11) (by omega)).1 2 (by unfold site;omega)
  rw [←run_add,show 11*(t/11)+t%11=t by omega] at u
  rw [u,idle]
  exact same (by unfold offset;omega)

theorem incoming (w : Wave x (site n) t) (l : t+2 < flightTime n) :
    x 2 = idle (offset n t) := by
  by_cases a : 2 < center (site n) t
  · rw [w.1 _ a,idle]
    exact same (by unfold phase center offset;omega)
  unfold Wave at w
  unfold flightTime at l
  rw [show center (site n) t = 2 by unfold center site at *;omega] at w
  have table : ∀ i : Fin 32, ∀ j : Fin 2,
      (flight (14+j.val)).testBit i.val=true → i.val.testBit 0=true := by decide +kernel
  have u := table ⟨word x 2 5,short ..⟩ ⟨t%26-14, by unfold center site at a;omega⟩
  dsimp only at u
  rw [show 14+(t%26-14)=t%26 by unfold center site at a;omega,
    word_bit _ _ (show 0<5 by decide),Int.natCast_zero,Int.add_zero] at u
  rw [u w.2,idle]
  rcases show t=26*n+14 ∨ t=26*n+15 by unfold center site at a;omega with rfl|rfl
  · rw [same (j:=40+39*14) (by unfold offset site;omega)];decide
  rw [same (j:=40+39*15) (by unfold offset site;omega)];decide

theorem contact (w : Wave x (site n) t) (l : t+2=flightTime n ∨ t+1=flightTime n) :
    x 2 = false := by
  unfold Wave at w
  unfold flightTime at l
  rw [show center (site n) t=1 by unfold center site;omega] at w
  have table : ∀ i : Fin 32, ∀ j : Fin 2,
      (flight (16+j.val)).testBit i.val=true → i.val.testBit 1=false := by decide +kernel
  have u := table ⟨word x 1 5,short ..⟩ ⟨t%26-16, by omega⟩
  dsimp only at u
  rw [show 16+(t%26-16)=t%26 by omega,word_bit _ _ (show 1<5 by decide)] at u
  exact u w.2

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Column
