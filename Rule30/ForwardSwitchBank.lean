import Rule30.ForwardSwitchMemory

/-!
A finite seed compiler. Prescribe the three starting bits and the
two target values at the first write of every station. Later stations
are added beyond the earlier records, leaving the earlier trajectories
unchanged. Inversion only occurs during preparation and decoding.
-/
namespace Rule30.ForwardSwitch
open RingScan ForwardReach ForwardBalance
open ForwardWall (Through Edge)

structure Input where
  initial : Triple
  targets : Pair
  deriving DecidableEq, Repr

def Block.encode (b : Block) (r : Input) : Frame :=
  let a := r.initial.a
  let p : Pair := ⟨r.initial.b,r.initial.c⟩
  let q := p.toggle a
  ⟨⟨a ^^ b.scheme.firstSign,q.left,q.right,r.targets.left⟩,r.targets.right⟩

def Frame.tape (v : Frame) : Tape
  | 0 => v.raw.a
  | 1 => v.raw.b
  | 2 => v.raw.c
  | 3 => v.raw.d
  | 4 => v.e
  | _ => false

def Block.input (b : Block) (r : Input) :=
  passes (b.store b.first (b.encode r).tape) b.first

structure Prepared (b : Block) (x : Tape) (r : Input) : Prop where
  low : Through x b.base b.d
  load : b.loaded x=r.initial
  other : (b.view x b.first).targets=r.targets

variable {b : Block} {x y : Tape} {r : Input} {c : Context}

theorem Block.encoded (b : Block) (r : Input) :
    b.view (b.input r) b.first=b.encode r := by
  rw [Block.view,Block.input,cancel]
  exact congrArg (fun w : Tape => Frame.mk ⟨w 0,w 1,w 2,w 3⟩ (w 4))
    (b.unpack b.first (b.encode r).tape)

theorem Active.prepared (h : Active b) (r : Input) :
    Prepared b (b.input r) r := by
  have a : Through (b.input r) b.base b.d := by
    apply ForwardReach.backward (t:=b.first)
    rw [Block.input,cancel]
    exact b.prefix _ _
  have p := h.localRun a
  have q : (b.view (b.input r) b.start).raw.a=r.initial.a := by
    rw [←p.1,b.encoded,Block.encode,Schedule.first]
    simp
  have e := p.2.1
  rw [q,b.encoded] at e
  have t := congrArg (fun v : Pair => v.toggle r.initial.a) e
  change ((Pair.mk r.initial.b r.initial.c).toggle r.initial.a).toggle r.initial.a=
    ((b.view (b.input r) b.start).data.toggle r.initial.a).toggle r.initial.a at t
  rw [Pair.cancel,Pair.cancel] at t
  refine ⟨a,?_,?_⟩
  · unfold Block.loaded Frame.low take
    rw [q,show (b.view (b.input r) b.start).raw.b=r.initial.b from
        congrArg Pair.left t.symm,
      show (b.view (b.input r) b.start).raw.c=r.initial.c from congrArg Pair.right t.symm]
  · rw [b.encoded]
    rfl

theorem Prepared.copy (p : Prepared b x r) (a : Through y x (b.d+5)) :
    Prepared b y r := by
  refine ⟨fun i e => (a i (by omega)).trans (p.low i e),?_,?_⟩
  · unfold Block.loaded Block.view
    rw [frame_same (a.time b.start)]
    exact p.load
  · rw [Block.view,frame_same (a.time b.first)]
    exact p.other

def Block.width (b : Block) := b.d+4265

def Block.append (b : Block) (r : Input) : Context :=
  ⟨fun i => if i≤b.d+5 then b.input r i else
    if i≤b.width then (ForwardReach.signal true).testBit (b.width-i) else false,b.width⟩

theorem Block.ready (b : Block) (r : Input) :
    ForwardBalance.Ready (b.append r) := by
  let w := ForwardReach.signal true
  let z := (b.append r).x
  have upper (i : Nat) (a : i<depth) : z (b.width-i)=w.testBit i := by
    unfold depth at a
    have e : b.d+5<b.width-i := by unfold Block.width;omega
    simp only [z,append,if_neg (by omega : ¬b.width-i≤b.d+5),
      if_pos (show b.width-i≤b.width by omega)]
    rw [show b.width-(b.width-i)=i by unfold Block.width;omega]
  have l : Leading z b.width w := by
    intro i a
    rw [behind,if_pos (by unfold depth at a;unfold Block.width;omega),upper _ a]
  have e : Edge z b.width := by
    constructor
    · exact (l.bit 0 (by decide) (by omega)).trans
        (show w.testBit 0=true by unfold w;decide +kernel)
    · intro i m
      simp [z,append,show ¬i≤b.d+5 by unfold Block.width at m;omega,
        show ¬i≤b.width by omega]
  refine ⟨e,⟨?_,_,l,signal_warm true⟩⟩
  change 29≤b.d+4265
  omega

theorem Active.install (h : Active b) (r : Input) :
    Prepared b (b.append r).x r := by
  apply (h.prepared r).copy
  intro i a
  simp [Block.append,a]

abbrev Program := Nat → Block → Input

def compile (y : Bool) (p : Program) : Nat → Context
  | 0 => ForwardBalance.origin y
  | i+1 =>
    let b := block (compile y p i) 0
    b.append (p i b)

def station (y : Bool) (p : Program) (i : Nat) := block (compile y p i) 0

variable {seed : Bool} {p : Program} {i n : Nat}

theorem valid (seed : Bool) (p : Program) (n : Nat) :
    ForwardBalance.Ready (compile seed p n) := by
  cases n with
  | zero => exact initial seed
  | succ i => exact (station seed p i).ready _

theorem built (seed : Bool) (p : Program) (i : Nat) :
    Active (station seed p i) ∧
    (compile seed p i).f+12802≤(station seed p i).d :=
  located (valid seed p i) 0

theorem monotone (seed : Bool) (p : Program) (e : i≤n) :
    (compile seed p i).f≤(compile seed p n).f := by
  induction e with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    have := (built seed p j).2
    change _≤(station seed p j).d+4265
    omega

theorem archive (seed : Bool) (p : Program) (e : i≤n) :
    Through (compile seed p n).x (compile seed p i).x (compile seed p i).f := by
  induction e with
  | refl => exact fun _ _ => rfl
  | @step j h ih =>
    have a := monotone seed p h
    obtain ⟨v,w⟩ := built seed p j
    intro k z
    exact ((v.install (p j (station seed p j))).low k (by omega)).trans (ih k z)

theorem bank (seed : Bool) (p : Program) (e : i<n) :
    let b := station seed p i
    Prepared b (compile seed p n).x (p i b) := by
  let b := station seed p i
  apply ((built seed p i).1.install (p i b)).copy
  apply (archive seed p (show i+1≤n from e)).short
  change b.d+5≤b.d+4265
  omega

theorem disjoint (seed : Bool) (p : Program) (e : i<n) :
    (station seed p i).d+4265<(station seed p n).d := by
  have r : (station seed p i).d+4265≤(compile seed p n).f := monotone seed p
    (show i+1≤n from e)
  have := (built seed p n).2
  omega

end Rule30.ForwardSwitch
