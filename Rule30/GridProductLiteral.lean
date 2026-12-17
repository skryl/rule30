import Rule30.GridProductJoint

/-!
A second comparison with no edits at all after initialization.
The same stationary port is tested on tapes with two independently
chosen literal digits followed by an alternating set of further
variable positions. This gives the absolute-time Pascal entry.
-/
namespace Rule30.Grid.Product
open Wire (Digits)
open Wire.Peres (Data)
open Wire.Stream (install beginTime)
open Transit.Integrals (cube pascal)

def letters (w : Digits) (d : Nat) (a b : Bool) : Digits := fun j =>
  if j=d then a else if j=d+1 then b else w j

def translate (x : Row) (c : Int) : Row := fun i => x (i+c)
def shift (m d : Nat) : Int := -↑(beginTime m+d+2)

def literalFamily (m : Nat) (p : Data) (d : Nat) : Family := fun a b w =>
  translate (install m p (letters w d a b)) (shift m d)

def literalRead (m : Nat) (p : Data) (d n : Nat) (a b : Bool) (w : Digits) :=
  run (install m p (letters w d a b)) n 1

def literalSum (m : Nat) (p : Data) (d n : Nat) (w : Digits) :=
  literalRead m p d n false false w ^^ literalRead m p d n true false w ^^
  literalRead m p d n false true w ^^ literalRead m p d n true true w

theorem equivariant (x : Row) (c : Int) (t : Nat) (i : Int) :
    run (translate x c) t i=run x t (i+c) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [run,run,step,step,ih,ih,ih,show i-1+c=i+c-1 by omega,show i+1+c=i+c+1 by omega]

theorem border (m : Nat) (p : Data) {w v : Digits} {k : Nat} (d : Nat)
    (h : Wire.Head.differs w v k) :
    Rightmost (translate (install m p w) (shift m d)) (translate (install m p v) (shift m d))
      (↑d+2-↑k) := by
  have f := Wire.Beat.difference (Wire.Stream.tail m p h)
  constructor
  · rw [translate,translate,show (↑d+2-↑k)+shift m d= -↑(beginTime m+k) by unfold shift;omega]
    exact f.1
  intro i l
  exact f.2 (i+shift m d) (by unfold shift;omega)

theorem direct (m : Nat) (p : Data) (d : Nat) : Inputs (literalFamily m p d) (d+2) := by
  constructor
  · intro w
    have a (b : Bool) : Wire.Head.differs (letters w d false b) (letters w d true b) d := by
      refine ⟨by simp [letters],?_⟩
      intro i l
      rw [letters,letters,if_neg (show i≠d by omega),if_neg (show i≠d by omega)]
    have b (a : Bool) :
        Wire.Head.differs (letters w d a false) (letters w d a true) (d+1) := by
      refine ⟨by simp [letters],?_⟩
      intro i l
      rw [letters,letters,if_neg (show i≠d+1 by omega),if_neg (show i≠d+1 by omega)]
    have z := border m p d (a false)
    have y := border m p d (a true)
    have g := border m p d (b false)
    have q := border m p d (b true)
    rw [show (↑d+2-↑d:Int)=2 by omega] at z y
    rw [show (↑d+2-↑(d+1:Nat):Int)=2-1 by omega] at g q
    exact ⟨z,y,g,q⟩
  · intro w i l
    let j := d+2+(-i).toNat
    have e (a b : Bool) : literalFamily m p d a b w i=
        (Wire.Beat.clock 0 (i+shift m d) ^^ w j) := by
      rw [literalFamily,translate,show i+shift m d= -↑(beginTime m+j) by unfold shift j;omega,
        literal,letters,if_neg (by unfold j;omega),if_neg (by unfold j;omega)]
    rw [mixed,e,e,e,e]
    simp
  intro a b w s
  have q := varied w (d+2+2*s+1)
  have f : Wire.Head.differs (letters w d a b)
      (letters (Transit.Integrals.flip w (d+2+2*s+1)) d a b) (d+2+2*s+1) := by
    constructor
    · simp (disch := omega) only [letters,if_neg]
      exact q.1
    intro i l
    rw [letters,letters,q.2 i l]
  have z := border m p d f
  rw [show (↑d+2-↑(d+2+2*s+1:Nat):Int)=level (s+1)+1 by unfold level;omega] at z
  exact z

theorem absolute (m : Nat) (p : Data) (d s n : Nat)
    (e : n=beginTime m+d+2*s+3) (w : Digits) :
    cube (d+2) s (literalSum m p d n) w=pascal (s+1) n := by
  have q := signature (direct m p d) s n w
  have f : response (literalFamily m p d) n (level s)=literalSum m p d n := by
    funext u
    simp only [response,mixed,Ruler.frame,literalFamily,equivariant,literalSum,literalRead,
      show level s+↑n+shift m d=1 by unfold shift level;omega]
  rwa [full,f] at q

end Rule30.Grid.Product
