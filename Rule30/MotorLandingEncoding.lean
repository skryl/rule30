import Rule30.MotorLandingWire

/-! A common preparation for a growing family of remote input sites.
The left background always has phase zero. The detector is at site zero.
The right side after the single input bit is arbitrary. -/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Landing
open Rotor.Front.Pair.Compass.Ribbon

def blocks (n : Nat) := 77+101*n
def time (n : Nat) := Cargo.travel (blocks n)
def anchor (t : Nat) : Int :=
  42*↑(t+1:Nat)+48+((-18*↑(t+1:Nat)-12)%137)

def ray (n : Nat) := anchor (time n)
def site (n : Nat) := address (ray n) (blocks n)

def seed (n : Nat) (a b : Bool) (w : Nat → Bool) : Row := fun i =>
  if i≤ray n then prelude (line (ray n)) (ray n) (time n) i else
  if i<site n then Cargo.patch a (i-ray n+Cargo.base (blocks n)) else
  if i=site n then b else w (i-site n-1).toNat

theorem timing (n : Nat) :
    time n+1=808+1010*n ∧ site n=ray n+750+909*n := by
  unfold time site address Cargo.base Cargo.travel blocks
  omega

theorem space (t : Nat) : Room (anchor t) t := by
  unfold Room head anchor
  omega

theorem plate {x c : Row} {t : Nat} (h : Low x c (anchor t) t) (i : Int) (hi : i<0) :
    x i=wall 0 i := by
  rw [lower h i (by unfold head anchor;omega)]
  unfold wall base
  rw [show (i-(head (anchor t) t-25*↑(t+1:Nat)))%137=(i-0)%137 by
    unfold head anchor;omega]

variable (n : Nat) (a b : Bool) (w : Nat → Bool)

theorem low : Low (seed n a b w) (line (ray n)) (ray n) (time n) :=
  fun _ hi => if_pos hi

theorem wired : Cable (seed n a b w) (ray n) (blocks n) a := by
  intro i lo hi
  rw [seed,if_neg (by omega),if_pos (by unfold site address;omega),show ray n+i-ray n=i by omega]

theorem literal : seed n a b w (site n)=b := by
  have e := (timing n).2
  rw [seed,if_neg (by omega),if_neg (by omega),if_pos rfl]

theorem wake (i : Nat) : seed n a b w (site n+1+↑i)=w i := by
  have e := (timing n).2
  rw [seed,if_neg (by omega),if_neg (by omega),if_neg (by omega),
    show (site n+1+↑i-site n-1).toNat=i by omega]

theorem single (i : Int) (ne : i≠site n) :
    seed n a false w i=seed n a true w i := by
  simp only [seed,if_neg ne]

theorem driven : Drive (seed n a b w) (line (ray n)) (ray n) (time n) (a ^^ b) := by
  have d := read (wired n a b w) (by unfold Cargo.travel blocks;omega) (by unfold blocks;omega)
  rw [←show site n=address (ray n) (blocks n) from rfl,literal] at d
  exact d

/-- A raw finite patch anchored at zero between the same two backgrounds. -/
def machine : Encoding where
  left := ⟨List.ofFn (fun i : Fin 137 => base (-1-↑i.val)),by rw [List.length_ofFn];decide⟩
  right := ⟨[false],by decide⟩
  start _ := 0
  data u := u

def box (x : Row) (size : Nat) := List.ofFn fun i : Fin size => x i.val

theorem boxed {x : Row} {size : Nat}
    (l : ∀ i<0, x i=wall 0 i) (h : ∀ i≥(size:Int), x i=false) :
    machine.row (box x size)=x := by
  funext i
  rw [Encoding.row]
  by_cases lo : i<0
  · rw [if_pos (show i<machine.start (box x size) from lo),l _ lo]
    simp only [machine,Period.read,List.get_eq_getElem,List.getElem_ofFn,
      List.length_ofFn,wall,base]
    congr 2
    omega
  rw [if_neg (show ¬i<machine.start (box x size) from lo)]
  simp only [machine,box,Int.sub_zero,List.length_ofFn]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,Int.toNat_of_nonneg (by omega : 0≤i)]
  rw [h i (by omega)]
  simp [Period.read]

def tail (s : List Bool) (i : Nat) := s[i]?.getD false

def encode (s : List Bool) :=
  box (seed n a b (tail s)) ((site n).toNat+1+s.length)

theorem encoded (s : List Bool) : machine.row (encode n a b s)=seed n a b (tail s) := by
  apply boxed (plate (low n a b (tail s)))
  intro i hi
  have e := (timing n).2
  have ge : 0≤ray n := by unfold ray anchor;omega
  rw [show i=site n+1+↑(i-site n-1).toNat by omega,wake,tail,List.getElem?_eq_none (by omega)]
  rfl

end Rule30.Quick.Seven.Library.Steer.Motor.Landing
