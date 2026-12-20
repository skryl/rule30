import Rule30.LampStopBorrowToggleContactOctetField

/-!
The entire eastern half-line east of the controller returns every
12,288 ticks, starting at tick zero. Pack the 192-bit header and
one period of the eastern ether. Two bits copied from the start of
that period complete the input to one step. The 129 words below are
consecutive 96-tick checkpoints, including the starting and ending rows.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field
open Ruler (frame)
open Packet (Has evolve)
set_option Elab.async false
set_option maxHeartbeats 35000000
set_option maxRecDepth 9000

def periodic (x : Row) := ∀i,201≤i → x (i+20)=x i

theorem stable {x : Row} (h : periodic x) (t : Nat) : periodic (frame x t) := by
  induction t with
  | zero => rw [Ruler.origin];exact h
  | succ t ih =>
    intro i l
    rw [HiddenTile.advance,HiddenTile.advance,ih i l,show i+20+1=i+1+20 by omega,
      ih (i+1) (by omega),show i+20+2=i+2+20 by omega,ih (i+2) (by omega)]

private def step (z : Nat) := evolve (Plan.Packed.join 1 212 z ((z >>> 192)%4)) 1 % 2^212
private def roll (z : Nat) : Nat → Nat
  | 0 => z
  | k+1 => roll (step z) k

private theorem shift {x : Row} {z : Nat} (u : Has x 9 212 z) (h : periodic x) :
    Has (frame x 1) 9 212 (step z) := by
  have ext : Has x (9+↑(212:Nat)) 2 ((z >>> 192)%4) := by
    intro i l
    rw [show 4=2^2 by rfl,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and,
      Nat.testBit_shiftRight,u _ (by omega),
      show 9+↑(212:Nat)+↑i=9+↑(192+i:Nat)+(20:Int) by omega,h _ (by omega)]
  have a := Dial.advance (b:=212) (u.append ext) 1 (by decide)
  intro i l
  rw [step,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and,a i l]

private theorem later {x : Row} {z : Nat} (u : Has x 9 212 z) (h : periodic x) (n : Nat) :
    Has (frame x n) 9 212 (roll z n) := by
  induction n generalizing x z with
  | zero => rw [Ruler.origin];exact u
  | succ n ih =>
    rw [roll,show n+1=1+n by omega,Ruler.add]
    exact ih (shift u h) (stable h 1)

private def checkpoints := 0x279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ed8a74e0f159279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1a576a96d3470279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ca36b2cefafd279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d18114a13e3304279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ed883736498d279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1a575ca8f6b3c279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ca348a2392b1279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1811611fee9c1279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ed8a43a79ccd279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1a5768ddac0bf279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ca368caeab16279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d181149fc44b71279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ed8817100d59279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1a575f67eb195279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ca34be3e6156279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1811637b8a547279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ed8a74c75fd3279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1a576a95e0c12279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ca36b2f4debb279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d18114a1108be6279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ed8837142a6c279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1a575caabdc22279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ca348a08fa07279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1811611daaa83279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ed8a438dc4be279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1a5768de88f61279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ca368c999534279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d181149febbd9c279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ed88173021cd279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1a575f65db162279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ca34be0bbc66279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d18116379a7f61279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ed8a74e1bfd0279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1a576a96c1624279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ca36b2cf36be279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d18114a13f077d279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ed8837371c7c279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1a575ca8e144b279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ca348a22e225279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1811611ff35bd279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ed8a43a6b0aa279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1a5768ddbebee279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ca368caf470d279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d181149fc50f90279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ed881711ecf6279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1a575f67f36ea279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ca34be3f2881279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1811637b9f6bd279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ed8a74c6f4d1279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1a576a95f9f56279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ca36b2f55595279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d18114a1119488279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ed88371587bc279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1a575caaae111279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ca348a099bac279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1811611db3120279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ed8a438c8f70279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1a5768de931fa279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ca368c982d12279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d181149feaa4cc279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ed881731456a279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1a575f65c36e2279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ca34be0a6b40279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d18116379b74b4279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ed8a74e0f24c279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1a576a96d3618279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ca36b2cef891279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d18114a13e30ce279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ed8837364a78279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1a575ca8f69de279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ca348a239191279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1811611feeaf7279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ed8a43a79fec279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1a5768ddac218279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ca368caea915279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d181149fc44835279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ed8817100f29279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1a575f67eb2b3279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ca34be3e6201279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1811637b8a695279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ed8a74c75c6e279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1a576a95e0f0d279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ca36b2f4dcbc279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d18114a11089b3279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ed8837142842279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1a575caabdfff279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ca348a08f975279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1811611daa849279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ed8a438dc670279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1a5768de88c61279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ca368c9996db279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d181149febbfef279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ed8817302250279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1a575f65db330279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ca34be0bbeb5279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d18116379a7ce6279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ed8a74e1bc41279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1a576a96c149a279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ca36b2cf358e279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d18114a13f0465279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ed8837371edb279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1a575ca8e1709279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ca348a22e0e0279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1811611ff37ad279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ed8a43a6b35d279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1a5768ddbe8ad279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ca368caf4470279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d181149fc50d79279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ed881711ee7a279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1a575f67f3575279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ca34be3f2a39279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1811637b9f5a6279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ed8a74c6f7c4279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1a576a95f9c9e279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ca36b2f55768279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d18114a1119661279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ed883715859a279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1a575caaae2c2279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ca348a09987e279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1811611db3237279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ed8a438c8c29279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1a5768de9338e279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ca368c982edc279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d181149feaa78c279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ed88173147ec279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1a575f65c344d279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ca34be0a68e3279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d18116379b77db279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ed8a74e0f159
private def word (k : Nat) := (checkpoints >>> (212*k)) % 2^212
private theorem load : ∀d,∀i:Fin 212,
    (word 0).testBit i.val=source d (9+↑i.val) := by decide +kernel
private theorem pass : ∀i:Fin 128,roll (word i.val) 96=word (i.val+1) := by
  decide +kernel
private theorem close : word 128=word 0 := by decide +kernel

private theorem reached (d : Bool) (k : Nat) (l : k≤128) :
    Has (frame (source d) (96*k)) 9 212 (word k) := by
  induction k with
  | zero =>
    rw [Nat.mul_zero,Ruler.origin]
    exact fun i m=>load d ⟨i,m⟩
  | succ k ih =>
    rw [Nat.mul_succ,Ruler.add,←show roll (word k) 96=word (k+1) from pass ⟨k,l⟩]
    exact later (ih (by omega)) (stable (east d) _) _

private theorem period (d : Bool) (i : Int) (l : 9≤i) :
    frame (source d) 12288 i=source d i := by
  have a := reached d 128 (by decide)
  rw [close,show 96*128=12288 by rfl] at a
  by_cases m : i<221
  · have h := (a (i-9).toNat (by omega)).symm.trans (load d ⟨(i-9).toNat,by omega⟩)
    dsimp only at h
    rw [show 9+↑(i-9).toNat=i by omega] at h
    exact h
  rw [←show i-20+20=i by omega, stable (east d) _ (i-20) (by omega),
    east d _ (by omega)]
  exact period d (i-20) (by omega)
termination_by (i-9).toNat
decreasing_by omega

theorem reset (d : Bool) (k : Nat) (i : Int) (l : 9≤i) :
    frame (source d) (12288*k) i=source d i := by
  induction k generalizing i with
  | zero => rw [Nat.mul_zero,Ruler.origin]
  | succ k ih =>
    rw [Nat.mul_succ,Ruler.add,Ruler.same ih _ _ l,period d i l]

theorem ground (d : Bool) (k : Nat) (i : Int) (l : 9≤i) :
    visitAt d k i=start d i := by
  rw [visitAt,start,←Ruler.add,Nat.add_comm,Ruler.add,Ruler.same (reset d k) _ _ l]

/-- The final 192 ticks of one period start with this fixed strip. -/
theorem approach : Has (frame (source false) 12096) 9 212
    0x279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ca36b2cefafd := by
  have h := reached false 126 (by decide)
  rw [show word 126=0x279efe7bf9ef27bc9e7bc9ef27bc5c78774f063d1ca36b2cefafd
      by decide +kernel] at h
  exact h

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field
