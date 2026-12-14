import Rule30.DualWords
import Rule30.DualHand

/-!
Check the 256 words in parallel, one bit per word. A carry in one
lane is hot if its latest bit is one, warm if only the previous bit
is one and cold otherwise. The projection proof below connects every
lane to the ordinary three-state automaton.
-/
namespace Rule30.Twin.Dual.Pack
open RingScan RingScan.Carry Loop

def ones := 2^256-1

structure Lane where
  bit : Nat
  prev : Nat
  deriving DecidableEq

def decode (b c : Bool) : Carry := if b then hot else if c then warm else cold

def Lane.sample (p : Lane) (f : Code) : Carry :=
  decode (p.bit.testBit f.val) (p.prev.testBit f.val)

def Lane.move (p : Lane) (b : Nat) : Lane := ⟨b ^^^ (p.bit ||| p.prev),p.bit⟩

def Lane.fix (p : Lane) : Lane := ⟨p.bit,p.bit ||| p.prev⟩

def single (q : Carry) : Lane :=
  ⟨if q.bit then ones else 0,if q.opened then ones else 0⟩

theorem all_bits (f : Code) : ones.testBit f.val=true := by
  rw [ones,Nat.testBit_two_pow_sub_one]
  exact decide_eq_true f.isLt

theorem single_lane (q : Carry) (f : Code) : (single q).sample f=q := by
  cases q <;> simp [single,Lane.sample,Carry.bit,Carry.opened,all_bits,decode]

theorem move_sample (p : Lane) (b : Nat) (f : Code) :
    (p.move b).sample f = (p.sample f).next (b.testBit f.val) := by
  simp only [Lane.move,Lane.sample,Nat.testBit_xor,Nat.testBit_or]
  cases p.bit.testBit f.val <;> cases p.prev.testBit f.val <;>
    cases b.testBit f.val <;> rfl

theorem fix_sample (p : Lane) (f : Code) : p.fix.sample f=p.sample f := by
  simp only [Lane.fix,Lane.sample,Nat.testBit_or]
  cases p.bit.testBit f.val <;> cases p.prev.testBit f.val <;> rfl

structure Track where
  x : Lane
  y : Lane
  z : Lane
  deriving DecidableEq

def Track.sample (v : Track) (f : Code) : Triple :=
  ⟨v.x.sample f,v.y.sample f,v.z.sample f⟩

def Track.move (v : Track) (b : Nat) : Track :=
  let x := v.x.move b
  let y := v.y.move x.bit
  ⟨x,y,v.z.move y.bit⟩

def Track.fix (v : Track) : Track := ⟨v.x.fix,v.y.fix,v.z.fix⟩

def initial (q : Triple) : Track := ⟨single q.x,single q.y,single q.z⟩

theorem start (q : Triple) (f : Code) : (initial q).sample f=q := by
  simp only [initial,Track.sample,single_lane]

theorem sample_bit (p : Lane) (f : Code) : p.bit.testBit f.val=(p.sample f).bit := by
  rw [Lane.sample]
  cases p.bit.testBit f.val <;> cases p.prev.testBit f.val <;> rfl

theorem advance (v : Track) (b : Nat) (f : Code) :
    (v.move b).sample f=joint (v.sample f) (b.testBit f.val) := by
  simp only [Track.sample,Track.move,joint,move_sample,sample_bit]

theorem fixed (v : Track) (f : Code) : v.fix.sample f=v.sample f := by
  simp only [Track.fix,Track.sample,fix_sample]

structure Stack where
  lower : Track
  upper : Track
  deriving DecidableEq

def Stack.move (v : Stack) (b : Nat) : Stack :=
  let t := v.lower.move b
  ⟨t,v.upper.move t.z.bit⟩

def Stack.fix (v : Stack) : Stack := ⟨v.lower.fix,v.upper.fix⟩

def run (s : Pair) (q : Triple) : Nat → Stack
  | 0 => ⟨initial (current s),initial q⟩
  | i+1 => (run s q i).move (column i)

theorem lower (s : Pair) (q : Triple) (f : Code) (i : Nat) :
    (run s q i).lower.sample f=walks (current s) (word f) i := by
  induction i with
  | zero => exact start _ _
  | succ i ih => rw [run,Stack.move,walks];dsimp only;rw [advance,ih];rfl

theorem upper (s : Pair) (q : Triple) (f : Code) (i : Nat) :
    (run s q i).upper.sample f=walks q (output (current s) (word f)) i := by
  induction i with
  | zero => exact start _ _
  | succ i ih =>
    rw [run,Stack.move,walks]
    dsimp only
    rw [advance,ih,sample_bit]
    have a := congrArg (fun t => t.z.bit) (lower s q f (i+1))
    rw [run,Stack.move] at a
    exact congrArg (joint _) a

end Rule30.Twin.Dual.Pack
