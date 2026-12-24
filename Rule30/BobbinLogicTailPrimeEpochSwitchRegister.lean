import Rule30.BobbinLogicTailPrimeEpochSwitchAlign

/-!
A uniform unbounded accumulator. For each rank the same two maps
serve every initial two-bit controller and every natural input.
Initialization is a finite reference shift of size linear in the input
value at that rank. The controller cycles every four visits. There is
no branch on the accumulator itself.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Switch.Register
open Readout
open Arithmetic (Transform Unitriangular)

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

abbrev Model := Pair × Nat

def tick (p : Chain.Signs) (v : Model) : Model :=
  (count p.a v.1, v.2 + (hit p v.1).toNat)

def runModel (p : Chain.Signs) (v : Model) : Nat → Model
  | 0 => v
  | t+1 => tick p (runModel p v t)

def display (v : Model) : Tape
  | 0 => v.1.1
  | 1 => v.1.2
  | j+2 => v.2.testBit j

/-- The first term takes at most three visits. The second prepares
    the entire natural operand, independently of future execution. -/
def loadTime (s : Tape) (R : Nat → Nat) (i : Nat) (v : Model) :=
  position s R i v.1+4*v.2

def install (s : Tape) (R : Nat → Nat) (i : Nat) (p : Chain.Signs) (v : Model) :=
  let ref := reference s R i p
  shift ref i (loadTime ref R i v)

variable {s : Tape} {R : Nat → Nat} {i d : Nat} {u : Nat → Bool} {p : Chain.Signs}

theorem prepare (s : Tape) (R : Nat → Nat) (i : Nat) (p : Chain.Signs) (v : Model) :
    ∃k<12+4*v.2,install s R i p v=shift s i k := by
  let ref := reference s R i p
  refine ⟨Readout.base s R i p+loadTime ref R i v,?_,shifts ..⟩
  have z := base_lt s R i p
  have y := position_lt ref R i v.1
  unfold loadTime
  omega

private theorem begin_model (h : Tower s d R) (a : Device s R i u p)
    (e : ∀r<4,Readout.total s R i p r=0) (v : Model) :
    pairAt s R i (loadTime s R i v)=v.1 ∧ Readout.total s R i p (loadTime s R i v)=v.2 := by
  rw [loadTime,lap_pair h,position_ok h,blocks a,e _ (position_lt ..),Nat.zero_add]
  exact ⟨rfl,rfl⟩

private theorem evolution (a : Device s R i u p) (v : Model) (k : Nat)
    (q : pairAt s R i k=v.1) (z : Readout.total s R i p k=v.2) (t : Nat) :
    pairAt s R i (k+t)=(runModel p v t).1 ∧
    Readout.total s R i p (k+t)=(runModel p v t).2 := by
  induction t with
  | zero => exact ⟨q,z⟩
  | succ t ih =>
    rw [←Nat.add_assoc,next_pair a,Readout.total,ih.1,ih.2,runModel]
    exact ⟨rfl,rfl⟩

def Simulates (s : Tape) (R : Nat → Nat) (i : Nat) (p : Chain.Signs)
    (decode : Transform) (v : Model) :=
  (∀t,
    let y := runModel p v t
    pairAt s R i t=y.1 ∧ y.2.testBit 0=Readout.low s R i p t ∧
    decode (wires s R i t)=display y) ∧
  ∀k,(runModel p v (4*k)).2=v.2+k

private theorem simulation (h : Tower s d R) (a : Device s R i u p)
    (e : ∀r<4,Readout.total s R i p r=0) (v : Model) (decode : Transform)
    (c : ∀t,decode (wires s R i t)=Readout.value s R i p t) :
    Simulates (shift s i (loadTime s R i v)) R i p decode v := by
  obtain ⟨b,n⟩ := begin_model h a e v
  have f := evolution a v _ b n
  constructor
  · intro t
    obtain ⟨x,y⟩ := f t
    dsimp only
    rw [pairAt,shifted_entry,shifted_wires,c,Readout.low,shifted_entry]
    refine ⟨x,?_,?_⟩
    · rw [←y]
      exact first_bit a _
    funext j
    match j with
    | 0 => exact congrArg Prod.fst x
    | 1 => exact congrArg Prod.snd x
    | j+2 => exact congrArg (fun m : Nat => m.testBit j) y
  intro k
  rw [←(f (4*k)).2,blocks a,n]

/-- Both maps are independent of the input and of time. The physical
    low pair is already literal. Reading parity requires at most two
    sites, while reading an arbitrary bit uses a finite prefix. -/
def Uniform (s : Tape) (d : Nat) (R : Nat → Nat) (i : Nat) (p : Chain.Signs) :=
  ∃decode encode : Transform,
    Unitriangular decode ∧ Unitriangular encode ∧
    (∀w,encode (decode w)=w) ∧ (∀w,decode (encode w)=w) ∧
    ∀v : Model,
      let w := install s R i p v
      read w=initial false ∧
      (∃k<12+4*v.2,Edge w (edgeBound d i k)) ∧
      Simulates w R i p decode v

theorem uniform (h : Tower s d R) (e : Edge s d) (a : Device s R i u p) :
    Uniform s d R i p := by
  let k := Readout.base s R i p
  have tower' := h.shift i k
  have device' := shift_device h a k
  obtain ⟨decode,encode,f,g,v,w,c,_,_⟩ := Readout.code tower' device'
  refine ⟨decode,encode,f,g,v,w,fun input => ?_⟩
  obtain ⟨t,l,z⟩ := prepare s R i p input
  refine ⟨?_,⟨t,l,?_⟩,simulation tower' device' (Readout.aligned h a) input decode c⟩
  · rw [z]
    exact h.reset _
  rw [z]
  exact shifted_edge e _ _

/-- All ranks are available from the same reference hierarchy.
    Each choice of initial data is compiled to its own finite patch. -/
theorem accumulators :
    ∃d R g,Tower (input false empty) d R ∧ Connected (input false empty) R g ∧
      ∀i,Uniform (input false empty) d R i (g i) := by
  obtain ⟨d,e⟩ := blank false
  obtain ⟨R,h⟩ := tower (installed false empty) e
  obtain ⟨g,c⟩ := h.connected e
  exact ⟨d,R,g,h,c,fun i => uniform h e (c i).1⟩

end Field.Pair.Prime.Epoch.Half.Memory.Switch.Register
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
