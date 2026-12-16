import Rule30.FlareResidueHeader
import Rule30.FlareBobbinTaps

namespace Rule30.TagResidue

/-! A bounded number of genuine moving cells determines the header.
Their addresses and comparison values may depend on the visit number. -/
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue.Flare.Bobbin (bitLift)
variable {p : CTS.Program} {s y : State p} {q r : Fin p.size} {xs ys : Tape p}
variable {i j k t n : Nat}
variable {c : Clock} {a b m d : Nat}

def sample (c : Clock) (x : Row) (j d : Nat) :=
  (List.range d).map fun i => x (c.tap (j+i))

theorem samples (c : Clock) (x y : Row) (j d : Nat) :
    sample c x j d = sample c y j d ↔
    ∀ i, j≤i → i<j+d → x (c.tap i)=y (c.tap i) := by
  rw [sample,sample,List.map_inj_left]
  simp only [List.mem_range]
  constructor
  · intro h i l u
    simpa only [Nat.add_sub_of_le l] using h (i-j) (by omega)
  exact fun h i l => h _ (by omega) (by omega)

theorem consecutive (c : Clock) (e : a%2^j=b%2^j) (d : Nat) :
    sample c (c.row a) j d=sample c (c.row b) j d ↔
      a%2^(j+d)=b%2^(j+d) := by
  rw [samples]
  constructor
  · induction d with
    | zero => exact fun _=>e
    | succ d ih =>
      intro g
      exact bitLift (j:=j+d) c (ih fun i l u=>g i l (by omega)) (g (j+d) (by omega) (by omega))
  intro h i _ hi
  exact (c.band ..).mp ((c.residue ..).mpr h) _ (c.decreasing hi)
    (by unfold Clock.tap;omega)


theorem calibrate (c : Clock) (e : (c.E+t)%2^j=a%2^j) (d : Nat) :
    sample c (c.row t) j d=sample c (c.row (c.offset a (j+d))) j d ↔
      (c.E+t)%2^(j+d)=a%2^(j+d) := by
  have l : c.check (c.row t) a j=true := (c.test ..).mpr e
  have g : c.check (c.row (c.offset a (j+d))) a j=true := by
    rw [c.test,c.offset_age,Nat.pow_add,Nat.mul_assoc,Nat.add_mul_mod_self_left]
  have h := ((c.residue ..).mp l).trans ((c.residue ..).mp g).symm
  exact (consecutive c h d).trans ((c.residue ..).symm.trans (c.test ..))

def tapCount (p : CTS.Program) := 1+width p+width p
def readAt (c : Clock) (x : Row) (p : CTS.Program) (k : Nat) :=
  sample c x (rank p k+1) (tapCount p)

def lookup (c : Clock) (k : Nat) (h : Header p) :=
  readAt c (c.row (c.offset (stamp k h) (bandEnd p k))) p k

theorem read (e : c.E+t=age k s) (h : Header p) :
    readAt c (c.row t) p k=lookup c k h ↔ head s=h := by
  have a : (c.E+t)%2^(rank p k+1)=stamp k h%2^(rank p k+1) := by
    rw [e,sameLow k s h]

  have b := calibrate c a (tapCount p)
  rw [show rank p k+1+tapCount p=bandEnd p k by unfold tapCount bandEnd;omega,e,
    extract] at b
  exact b

def reference (c : Clock) (p : CTS.Program) (k : Nat) :=
  c.row (c.offset (base p^k) (rank p k+2)) (c.tap (rank p k+1))

def quiet (c : Clock) (p : CTS.Program) (k : Nat) (x : Row) :=
  x (c.tap (rank p k+1))=reference c p k

theorem empty (e : c.E+t=age k s) :
    quiet c p k (c.row t) ↔ s.ones=[] := by
  have a : (c.E+t)%2^(rank p k+1)=base p^k%2^(rank p k+1) := by
    have l : 0<base p^k := Nat.pow_pos (by have := big p;omega)
    rw [e,age,Nat.pow_succ,place,Nat.mul_mod_mul_left,oddSize,Nat.mul_one,
      Nat.mod_eq_of_lt (by omega : base p^k<base p^k*2)]
  have b := calibrate c a 1
  rw [e,isEmpty] at b
  simpa only [quiet,reference,sample,show List.range 1=[0] by rfl,List.map,
    List.cons.injEq,and_true,Nat.add_zero] using b


end Rule30.TagResidue
