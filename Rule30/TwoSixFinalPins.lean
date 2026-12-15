import Rule30.TwoSixFinalInput

/-!
Even the stationary receiver can be prepared with the two low-digit
test pins left unset. Only the three launch cells need to be installed
afterwards. The lower half agrees by an inverse-cone argument at tick 1.
-/
namespace Rule30.Two.Six.Final
open Ruler Rotor.Front.Pair.Compass
open Cell (Job)
open Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade.Alarm
open Duplex.Signed (fitted neutral)

variable {m : Nat} (z : Job m)

def blank := fitted (input z false false) (n z)

def set (a b : Bool) : Row := fun i =>
  if i=startAt z+1 then a else if i=startAt z+2 then b else if i=startAt z+3 then !a else blank z i

def watch := set z (Cell.sense z.mode z.low).1 (Cell.sense z.mode z.low).2

theorem prescribed (a b : Bool) :
    set z a b (startAt z+1)=a ∧ set z a b (startAt z+2)=b ∧ set z a b (startAt z+3)=(!a) := by
  simp [set]

theorem independent (a b c d : Bool) (i : Int) (h : i≤startAt z ∨ startAt z+3<i) :
    set z a b i=set z c d i := by
  simp only [set,if_neg (by omega : i≠startAt z+1),if_neg (by omega : i≠startAt z+2),
    if_neg (by omega : i≠startAt z+3)]

theorem fitted_high (x : Row) (i : Int) (h : src (n z)≤i) : fitted x (n z) i=x i := by
  rw [fitted,mount.upper _ _ _ _ h,Int.sub_add_cancel]

theorem fixed (a b : Bool) (v : (a && b)=false) :
    set z a b=fitted (input z a b) (n z) := by
  have e : src (n z)+2*↑(8*Chain.size z+7:Nat)=startAt z := by
    rw [location];omega
  have h := neutral (x:=input z false false) (y:=input z a b) (n:=n z)
    (arrival z false false rfl).2 (arrival z a b v).2 (timing z)
    (fun i lo hi => by
      rw [e] at hi
      have eq : startAt z-16*n z≤i := by unfold n at *;omega
      rw [lower z _ _ _ eq hi,lower z _ _ _ eq hi])
  rw [e] at h
  have high (i : Int) (g : src (n z)≤i) : set z a b i=fitted (input z a b) (n z) i := by
    rw [fitted_high z _ _ g,set,blank,fitted_high z _ _ g,input,input]
    split <;> first | rfl | skip
    split <;> first | rfl | skip
    split <;> rfl
  have top (i : Int) (l : startAt z-1≤i) (r : i<startAt z-1+2*↑(1:Nat)) :
      blank z i=fitted (input z a b) (n z) i := by
    rw [← high _ (by omega),set,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  funext i
  by_cases l : src (n z)≤i
  · exact high _ l
  rw [set,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  exact unique top (fun k r => h _ (by omega)) i (by omega)

theorem installed : watch z=fitted (physical z) (n z) := fixed z _ _ (Chain.valid z)

theorem patch (i : Int) :
    (i<cut (n z)-10*finish (n z)-240 → watch z i=stock 0 i) ∧
    (startAt z+3<i → watch z i=false) := by
  rw [installed]
  refine ⟨mount.patch _ _ _ _,fun hi => ?_⟩
  have l := location z
  rw [fitted_high z _ _ (by omega),physical,input,if_neg (by omega),if_neg (by omega),
    if_neg (by omega),plan,
    Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade.aim.outside _ _ _ _ _ _ (by omega),
    Chain.base,decide_eq_false (by omega)]

end Rule30.Two.Six.Final
