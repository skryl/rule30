import Rule30.DoubleTapeProbeDriveRead

/-! A signed carry test uses the raw low digit plus a local
spacetime window at the requested depth. The last adjacent cell
handles an odd gap. No intermediate helper sites are read. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet
open Ruler
set_option Elab.async false

def delay (j : Int) := (-7-j).toNat/2

def Screen (x : Row) (j : Int) :=
  Supply.Quiet x j (delay j) ∧
    (j+2*delay j< -7 → frame x (delay j) (j+1)=false)

def Test (x : Row) (m : Mode) (k : Nat) :=
  read (frame x 1) m=0 ∧ Screen x (point m (sign x) k)

variable {m : Mode} {b : Bool} {x : Row} {j : Int} {q : Nat}

theorem lastCell (e : Supply.Blank x j q) :
    frame x q (j+1)=x (j+2*q+1) := by
  induction q generalizing x with
  | zero =>
    rw [Ruler.origin]
    congr 1
    omega
  | succ q ih =>
    rw [Nat.add_comm,Ruler.add,ih e.step,Rotor.tick,
      e _ (by omega) (by omega),e _ (by omega) (by omega),Bool.false_or,Bool.false_xor]
    congr 1
    omega

theorem screen (l : j≤ -7) : Screen x j ↔ ∀ i, j<i → i≤ -7 → x i=false := by
  constructor
  · rintro ⟨h,g⟩ i lo hi
    have e := Supply.blank.mpr h
    by_cases s : i≤j+2*delay j
    · exact e _ lo s
    have a := g (by omega)
    rw [lastCell e,show j+2*delay j+1=i by unfold delay at *;omega] at a
    exact a
  intro g
  have e : Supply.Blank x j (delay j) :=
    fun i lo hi => g i lo (by unfold delay at hi;omega)
  refine ⟨Supply.blank.mp e,fun ht => ?_⟩
  rw [lastCell e,g _ (by omega) (by omega)]

theorem row.test (h : m≠alternate) (b : Bool) (n k : Nat) :
    Test (row m b n) m k ↔ n%radix k=0 := by
  have a := (seed.ready m b).successive h n
  have low : Octet.read (frame (row m b n) 1) m=0 ↔ n%8=0 := by
    rw [row,a.measure.1]
    cases b <;> simp [after] <;> omega
  rw [Test,low,(row.layout h b n).1,screen (point.west ..)]
  constructor
  · rintro ⟨l,e⟩
    have u : upper (row m b n) m k=0 := by
      dsimp only [upper]
      rw [(row.layout h b n).1,(row.layout h b n).2,l,Nat.mul_zero]
      apply (carries m b).unique (Nat.two_pow_pos _)
      intro i gt
      rw [Transit.Front.sample,Nat.mul_zero,Nat.zero_add,Ruler.origin,Nat.zero_add,
        (driver m b).clean]
      exact (e _ ((carries m b).earlier gt) (point.west m b i)).symm
    rw [row.high h] at u
    rw [radix,Nat.mod_mul,l,u]
  intro z
  have l : n%8=0 := by rw [radix,Nat.mod_mul] at z;omega
  refine ⟨l,?_⟩
  obtain ⟨d,u⟩ := Nat.dvd_of_mod_eq_zero z
  intro i lo hi
  have g := (carries m b).right k 0 d lo
  rw [Nat.zero_add,Ruler.origin] at g
  rw [row,stamp,u,radix,←Nat.mul_assoc,←Nat.mul_assoc]
  exact g.trans ((seed.edge m b).2 _ (by omega))

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet
