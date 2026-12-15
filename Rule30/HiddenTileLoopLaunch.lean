import Rule30.HiddenTileLoopMove

/-! The initial register is one real site. An early or late signal
enters the same supplied program after 48 ticks. -/
namespace Rule30.HiddenTile.Loop
open Buffer (Loaded tone)
open Ruler (frame)

def low (s : Program) := Restart.under (tone false) (-17) 48 (shift (-17) (material s))

def high (s : Program) : Row := fun i =>
  if i< -65 then low s i else
  if i<0 then (Buffer.word false).testBit (i+65).toNat else
  (0xa0a9ca53f4 : Nat).testBit i.toNat

def launch (s : Program) (b : Bool) := if b then high s else Register.set (high s) 5 false

variable {s : Program} {x : Row} {b : Bool}

theorem loaded (s : Program) : Buffer.Loaded (high s) 0 false ⟨1,by decide⟩ := by
  constructor
  · intro i hi
    rw [high,if_neg (by omega),if_pos (by omega),
      show ((0:Int)-65+↑i+65).toNat=i by omega]
  refine ⟨3,by decide,?_⟩
  rw [show (Buffer.source ⟨1,by decide⟩).value 3=0xa0a9ca53f4 by decide +kernel]
  intro i _
  rw [high,if_neg (by omega),if_neg (by omega),show ((0:Int)+↑i).toNat=i by omega]

theorem single (s : Program) (i : Int) : launch s false i≠launch s true i ↔ i=5 := by
  have h : high s 5=true := (loaded s).contact
  by_cases e : i=5
  · simp [launch,Register.set,e,h]
  simp [launch,Register.set,e]

theorem starts (s : Program) (b : Bool) :
    (∀ t, t<48 → Strip (frame (launch s b) t) (-65) 2 (tone false t)) ∧
    Buffer.Signal (frame (launch s b) 48) (-65) b := by
  cases b
  · exact (loaded s).clear
  exact ⟨fun _ h => (loaded s).pair (by unfold Buffer.finish;omega),(loaded s).out⟩

theorem initial (s : Program) (b : Bool) :
    State s (-17) b (run (launch s b) 48) := by
  obtain ⟨f,g⟩ := starts s b
  refine ⟨Buffer.position g,?_⟩
  change ∀ i : Int, i< -17 → run (launch s b) 48 i=shift (-17) (material s) i
  apply Restart.realized (d:=48) (t:=0) (c:=tone false)
  · intro i hi
    rw [run,launch]
    split
    · rw [high,if_pos (by omega)];rfl
    rw [Register.set,if_neg (by omega),high,if_pos (by omega)]
    rfl
  intro t ht
  rw [Nat.zero_add]
  exact f t ht

theorem silentOutside (s : Program) (b : Bool) (i : Int) (h : 40≤i) :
    launch s b i=false := by
  have f : (0xa0a9ca53f4 : Nat).testBit i.toNat=false :=
    Nat.testBit_lt_two_pow (by
      have z : 2^40≤2^i.toNat := Nat.pow_le_pow_right (by decide) (by omega)
      exact Nat.lt_of_lt_of_le (by decide) z)
  cases b <;> simp [launch,Register.set,high,show i≠5 by omega,show ¬i< -65 by omega,show ¬i<0 by omega,f]

end Rule30.HiddenTile.Loop
