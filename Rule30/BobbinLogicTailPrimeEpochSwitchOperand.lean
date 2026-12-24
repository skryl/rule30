import Rule30.BobbinLogicTailPrimeEpochSwitchTransfer

/-!
A physical realization of the finite operand and the independent
positive natural. Changing the natural never changes the lower raw
operands, even at later visits. One physical site is its signed parity
and changes exactly on an arithmetic operation.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Switch.Register.Split
open Arithmetic (Transform Unitriangular Agree)
open Ruler.Tapped.Flow (Digital)
open Transit

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

variable {s : Tape} {R : Nat → Nat} {d i m x y : Nat}
variable {p : Chain.Signs} {u : Nat → Bool} {f : Signals}

/-- The lower m raw digits are independent of the high operand
    throughout the computation. -/
theorem isolated (a : Digital f) (m x y t : Nat) :
    Agree m (f (setting f m x y+t)) (f (x+t)) := by
  intro j l
  rw [setting,Nat.add_right_comm,a.stable l]

/-- The instruction can also be selected by two literal cells. The
    auxiliary lower *raw* settings agree across all four inputs. -/
theorem raw_control (p : Digital f) {a b : Nat} (lt : a<b) (hi : b<m) :
    ∃aux l r z,∀u v,∃x<2^m,
      Agree m (f x) (Lag.branch aux a b u v) ∧
      (instruction f m x).changes=(z ^^ ((u ^^ l) && (v ^^ r))) :=
  control_at p p lt hi

def compile (s : Tape) (R : Nat → Nat) (i : Nat) (p : Chain.Signs)
    (c : Pair) (m x y : Nat) :=
  install s R i p (c,setting (physical s R i p) m x y-1)

/-- One schedule for every width and all operands. -/
def rows (w : Tape) (R : Nat → Nat) (i wait : Nat) : Signals :=
  fun t j => entry w i (4*t+wait) (R (i+(j+2)))

theorem rows_eq (h : Tower s d R) (a : Device s R i u p)
    (c : Pair) (hx : x<2^m) (hy : 0<y) (t : Nat) :
    let f := physical s R i p
    rows (compile s R i p c m x y) R i (delayToCarry s R i p c) t=
      f (setting f m x y+t) := by
  let f := physical s R i p
  have e := (independent f hx hy).1
  funext j
  have l := congrArg Prod.snd (observed_eq h a (c,setting f m x y-1) j t)
  dsimp only [observed] at l
  rw [Nat.sub_add_cancel e] at l
  exact l

/-- Both decoding maps are fixed before the operands are supplied.
    The safety condition precludes subtraction from zero. -/
def Behavior (f : Signals) (m x y : Nat) (decode : Transform) (trace : Signals) :=
  ∀t,let v := run f m (x,y) t
     let op := instruction f m v.1
     decode (trace t)=display m v ∧
     Agree m (trace t) (f (x+t)) ∧
     v.2.testBit 0=(trace t m ^^ f 0 m) ∧
     (trace t m ^^ trace (t+1) m)=op.changes ∧
     (op=.dec → 0<v.2)

theorem behavior (h : Tower s d R) (a : Device s R i u p)
    (c : Pair) (hx : x<2^m) (hy : 0<y) :
    let f := physical s R i p
    let decode := Post.convert f (content f m)
    let trace := rows (compile s R i p c m x y) R i (delayToCarry s R i p c)
    Behavior f m x y decode trace := by
  have g := physical_digits h i p
  dsimp only [Behavior]
  intro t
  rw [rows_eq h a c hx hy,rows_eq h a c hx hy,execute g hx hy,
    Post.convert.spec g (content_digits _ _),←Nat.add_assoc]
  exact ⟨rfl,isolated g m x y t,visible g _ _,(changes g _ _).symm,safe _ _ _⟩

def Independent (s : Tape) (d : Nat) (R : Nat → Nat) (i : Nat) (p : Chain.Signs)
    (m : Nat) :=
  let f := physical s R i p
  ∃decode encode : Transform,
    Unitriangular decode ∧ Unitriangular encode ∧
    (∀w,encode (decode w)=w) ∧ (∀w,decode (encode w)=w) ∧
    ∀c x y,x<2^m → 0<y →
      let w := compile s R i p c m x y
      read w=initial false ∧
      (∃k<12+4*(setting f m x y-1),Edge w (edgeBound d i k)) ∧
      Behavior f m x y decode (rows w R i (delayToCarry s R i p c)) ∧
      ∀j,run f m (x,y) (2^m*j)=(x,y+j)

theorem machine (h : Tower s d R) (e : Edge s d) (a : Device s R i u p) (m : Nat) :
    Independent s d R i p m := by
  let f := physical s R i p
  have g := physical_digits h i p
  have l := content_digits f m
  refine ⟨Post.convert f (content f m),Post.convert (content f m) f,
    Post.convert.unit g l,Post.convert.unit l g,Post.convert.undo g l,
    Post.convert.undo l g,fun c x y hx hy => ?_⟩
  obtain ⟨k,b,eq⟩ := prepare s R i p (c,setting f m x y-1)
  refine ⟨?_,⟨k,b,?_⟩,behavior h a c hx hy,fun j => ?_⟩
  · rw [compile,eq]
    exact h.reset _
  · rw [compile,eq]
    exact shifted_edge e _ _
  simpa only [Nat.zero_add,run] using gain g hx hy 0 j

end Field.Pair.Prime.Epoch.Half.Memory.Switch.Register.Split
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
