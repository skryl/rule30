import Rule30.TrackSpoolSpindleDuetDrive

/-!
Uniform bank of two-letter junctions. The complete Spindle stock is
preinstalled in the remaining portion of each lane. A common elapsed
time brings all physical NAND results to the X decoder ports.
-/
namespace Rule30.TrackSpool.Spindle.Duet
open HiddenTile.Ivy.Fifo (Word)
open StripPlan (Part)
open Ruler (frame)
open Reel (Plan span atLane)
set_option maxHeartbeats 4500000

abbrev Operands := Bool × Bool

def value (k : Nat) (s : Operands) := nand s.1 (pulse s.1 s.2 k)
def pilot (k : Nat) : Operands := (true,pulse true true k)
def inputWord (k : Nat) (u : List Operands) := u.map (value k)
def padded (n k : Nat) (u : List Operands) :=
  u++List.replicate (Burst.padding n+1) (pilot k)
def elapsed (k : Nat) := date k+15
def offset (k : Nat) := 30*k+20
def scale (D : Plan) (k : Nat) := D.width+k+1
def side (P : Word) (n k : Nat) (D : Plan) := span P n (scale D k)-8
def initial (P : Word) (n k : Nat) (D : Plan) (i : Nat) :=
  atLane P n (scale D k) i+↑(offset k)
def commands (P : Word) (n k : Nat) (D : Plan) (i : Nat) :=
  List.replicate k clock++(gate++Reel.codes P i 0 n (D.ops i))

def cells (P : Word) (n k : Nat) (D : Plan) (i : Nat) (s : Operands) (r : Nat) :=
  let b := side P n k D
  if r<b then
    if b-1-r<StripPlan.width (commands P n k D i) then
      StripPlan.bits (commands P n k D i) (b-1-r)
    else false
  else (pair s.1 s.2).testBit (r-b)

def bank (P : Word) (n k : Nat) (D : Plan) (u : List Operands) : Row := fun j =>
  let d : Int := ↑(offset k)+8
  if j<d then false else
  let p := Reel.pitch P n (scale D k)
  let i := (j-d).toNat/p
  match (padded n k u)[i]? with
  | none => false
  | some s => cells P n k D i s ((j-d).toNat%p)

theorem period (k : Nat) : value k (pilot k)=false := by
  by_cases e : k%2=0
  · rw [show k=2*(k/2) by omega,value,pilot]
    simp only [(up _ _).1]
    rfl
  rw [show k=2*(k/2)+1 by omega,value,pilot]
  simp only [(up _ _).2]
  rfl

theorem mapped (n k : Nat) (u : List Operands) :
    (padded n k u).map (value k)=Reel.padded (inputWord k u) n := by
  rw [padded,List.map_append,List.map_replicate,period]
  rfl

variable {P : Word} {n k i r : Nat} {D : Plan} {s : Operands} {u : List Operands}

theorem room (P : Word) (n k : Nat) (D : Plan) (i : Nat) :
    StripPlan.width (commands P n k D i)≤side P n k D ∧
    side P n k D+16=Reel.pitch P n (scale D k) := by
  have l (t : Nat) : StripPlan.width (List.replicate t clock)=30*t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [List.replicate_succ,StripPlan.width,ih,show clock.width=30 by rfl]
      omega
  rw [commands,StripPlan.width_append,l,StripPlan.width_append,show StripPlan.width gate=20 by rfl,
    Reel.size,D.size]
  unfold side Reel.pitch span scale
  omega

theorem cell (P : Word) (D : Plan) (h : (padded n k u)[i]?=some s)
    (l : r<Reel.pitch P n (scale D k)) :
    bank P n k D u (↑(offset k)+8+↑(r+Reel.pitch P n (scale D k)*i:Nat))=
      cells P n k D i s r := by
  have f : (↑(offset k)+8+↑(r+Reel.pitch P n (scale D k)*i:Nat)-((↑(offset k):Int)+8)).toNat=
      r+Reel.pitch P n (scale D k)*i := by omega
  simp only [bank]
  rw [if_neg (by omega),f]
  simp only [Nat.add_mul_div_left _ _ (Reel.pitchPos ..),Nat.div_eq_of_lt l,Nat.zero_add,h,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l]

theorem ready (P : Word) (D : Plan) (h : (padded n k u)[i]?=some s) :
    let x := bank P n k D u
    let j := initial P n k D i
    Two x j s.1 s.2 ∧ StripPlan.Ready x j (commands P n k D i) := by
  obtain ⟨l,p⟩ := room P n k D i
  have e : span P n (scale D k)=side P n k D+8 := by unfold Reel.pitch at p;omega
  dsimp only
  constructor
  · intro r a
    have q := cell P D h (r:=r+side P n k D) (by omega)
    rw [cells,if_neg (by omega),Nat.add_sub_cancel] at q
    simp only [Int.natCast_add,Int.natCast_mul] at q
    rw [initial,atLane]
    rw [←q];congr 1
    omega
  intro r a
  have q := cell P D h (r:=side P n k D-1-r) (by omega)
  rw [cells,if_pos (by omega),show side P n k D-1-(side P n k D-1-r)=r by omega,if_pos a] at q
  simp only [Int.natCast_add,Int.natCast_mul] at q
  rw [initial,atLane]
  rw [←q];congr 1
  omega

end Rule30.TrackSpool.Spindle.Duet
