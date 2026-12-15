import Rule30.DoubleTapeProbeDriveCarry

/-! Read the signed position to any requested precision on a
persistent-direction orbit. Neither elapsed time nor the initial
pin value is a decoder argument. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet
open Ruler Transit.Front
set_option Elab.async false

def sign (x : Row) := !x (-1)
def phase (x : Row) (m : Mode) :=
  let v := read (frame x 1) m
  if sign x then v else 7*v%8
def upper (x : Row) (m : Mode) (k : Nat) :=
  let b := sign x
  let r := point m b
  Transit.Front.find (seed m b) (block m) r 0 (period m*phase x m) (fun i => x (r i)) k
def magnitude (x : Row) (m : Mode) (k : Nat) := phase x m+8*upper x m k
def residue (x : Row) (m : Mode) (k : Nat) : Int :=
  let v : Int := magnitude x m k
  (if sign x then v else 0-v)%(radix k:Int)
def row (m : Mode) (b : Bool) (n : Nat) := stamp (seed m b) m n

variable {m : Mode}

theorem row.layout (h : m≠alternate) (b : Bool) (n : Nat) :
    sign (row m b n)=b ∧ phase (row m b n) m=n%8 := by
  have g := (seed.ready m b).successive h n
  have e : sign (row m b n)=b := by rw [sign,row,g.pin,Bool.not_not]
  refine ⟨e,?_⟩
  rw [phase,e,row,g.measure.1]
  cases b <;> simp [after] <;> omega

theorem row.high (h : m≠alternate) (b : Bool) (n k : Nat) :
    upper (row m b n) m k=n/8%2^k := by
  dsimp only [upper]
  rw [(row.layout h b n).1,(row.layout h b n).2]
  apply (carries m b).unique (Nat.mod_lt _ (Nat.two_pow_pos k))
  intro i l
  have g := (carries m b).periodic 0 (period m*(n%8)) (n/8%2^k) k (n/8/2^k) i l
  rw [Nat.mod_add_div] at g
  rw [←g,Transit.Front.sample,Nat.zero_add,Nat.pow_zero,Nat.mul_one,block,
    Nat.mul_assoc,←Nat.mul_add,Nat.mod_add_div]
  rfl

theorem row.read (h : m≠alternate) (b : Bool) (n k : Nat) :
    magnitude (row m b n) m k=n%radix k := by
  rw [magnitude,(row.layout h b n).2,row.high h,radix,Nat.mod_mul]

theorem row.signed (h : m≠alternate) (b : Bool) (n k : Nat) :
    residue (row m b n) m k=(if b then (n:Int) else -(n:Int))%(radix k:Int) := by
  dsimp only [residue]
  rw [row.read h,(row.layout h b n).1,Int.ofNat_emod]
  cases b
  · simp only [Bool.false_eq_true,if_false]
    rw [Int.sub_emod_emod,Int.zero_sub]
  exact Int.emod_emod ..

theorem row.step (h : m≠alternate) (b : Bool) (n k : Nat) :
    let z := row m b n
    residue (frame z (period m)) m k=
      (residue z m k+(if b then 1 else -1))%(radix k:Int) := by
  have e : frame (row m b n) (period m)=row m b (n+1) := by
    rw [row,row,stamp,stamp,Nat.mul_succ,Ruler.add]
  dsimp only
  rw [e,row.signed h,row.signed h,Int.emod_add_emod]
  cases b
  · simp only [Bool.false_eq_true,if_false,Int.natCast_add,Int.natCast_one]
    congr 1
    omega
  rfl

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet
