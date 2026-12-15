import Rule30.CompassQueueFlareRetryWindow

/-! Place the previous 37 input cells ten sites beyond the
steering register, leaving the same moving Queue dynamics over them. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor
open Quick.Seven.Library.Steer (base wall Present)
open Fast (Top)
open Pulse (Word)

def put (z : Nat) : Row := fun i =>
  if i<0 then base i else if i<42 then (0xe0aa9c7f2a:Nat).testBit i.toNat
  else z.testBit (i-42).toNat

def start (a b : Bool) := put (fuel a b)

def code : Encoding where
  left := ⟨List.ofFn fun k : Fin 137 => base (-1-↑k.val),by rw [List.length_ofFn];decide⟩
  right := ⟨[false],by decide⟩
  start _ := 0
  data w := List.ofFn fun i : Fin 79 =>
    start (w.head?.getD false) (w[1]?.getD false) ↑i.val

variable (a b : Bool)

theorem encoded : code.row (input a b)=start a b := by
  funext i
  rw [Encoding.row]
  simp only [code,List.length_ofFn]
  split
  · rename_i h
    simp only [start,put,h,if_true,Period.read,List.get_eq_getElem,List.getElem_ofFn,
      List.length_ofFn,base]
    congr 2
    omega
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,show (↑(i-0).toNat:Int)=i by omega]
    rfl
  have u : fuel a b<2^37 := by cases a <;> cases b <;> decide
  rw [start,put,if_neg (by omega),if_neg (by omega),Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le u (Nat.pow_le_pow_right (by decide) (by omega)))]
  simp [Period.read]

theorem prepared (z : Nat) : Present (put z) 0 true := by
  constructor
  · intro i hi
    rw [put,if_pos hi,wall,Int.sub_zero]
  intro i hi
  change i<32 at hi
  rw [put,if_neg (by omega),if_pos (by omega),Int.zero_add,show (↑i:Int).toNat=i by omega]
  exact (show ∀ i : Fin 32,(0xaa9c7f2a:Nat).testBit i.val=(0xe0aa9c7f2a:Nat).testBit i.val
    by decide +kernel) ⟨i,hi⟩

theorem supply (z : Nat) : Top (put z) 42 z := by
  intro i
  rw [put,if_neg (by omega),if_neg (by omega),show (42+↑i-(42:Int)).toNat=i by omega]

theorem upper : Top (start a b) 42 (fuel a b) := supply _

theorem switch (z e : Nat) :
    Copy.flip (put z) (42+↑e)=put (z ^^^ 2^e) := by
  funext i
  rw [Copy.flip,put,put,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases l : i<42
  · rw [if_neg (show i≠42+↑e by omega),if_pos l,if_pos l]
  by_cases h : i=42+↑e
  · rw [if_pos h,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),decide_eq_true (by omega),Bool.xor_true]
  rw [if_neg h,decide_eq_false (by omega),Bool.xor_false]

theorem retry : Copy.flip (start true true) 74=start false true :=
  switch (fuel true true) 32

theorem toggle :
    Copy.flip (start a false) (42+↑(second a))=start a true := by
  rw [start,switch,start]
  have h : (fuel a false ^^^ 2^(second a))=fuel a true := by cases a <;> decide
  rw [h]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor
