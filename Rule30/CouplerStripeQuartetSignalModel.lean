import Rule30.Basic

/-! Two snapshots displaced by the half-period. Exchange their
order on every tick. This makes the two possible inputs to each
snapshot complements of each other. -/
namespace Rule30.WriteChain.Quartet.Signal
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

abbrev Block := Fin 64
abbrev Frame := Block × Block

def shift (a : Block) (q : Bool) : Block :=
  let b := (!q).toNat
  ⟨((4*a.val+2*b+1) ^^^ ((2*a.val+b) ||| a.val)) % 64,Nat.mod_lt _ (by decide)⟩

def step (v : Frame) (q : Bool) : Frame := (shift v.2 (!q),shift v.1 q)

def read (v : Frame) := 2*(v.1.val/32)+v.2.val/32

def key (v : Frame) := 64*v.1.val+v.2.val

structure Data where
  codes : Nat
  edges : Nat
  ranks : Nat → Nat

namespace Data
variable (d : Data)

def label (v : Frame) := (d.codes >>> (9*key v))%512
def node (i : Nat) := (d.edges >>> (41*i))%2^41
def left (i : Nat) := d.node i%512
def right (i : Nat) := (d.node i >>> 9)%512
def hop (i : Nat) (q : Bool) := if q then d.right i else d.left i
def rev (i : Nat) := (d.node i >>> 18)%512
def bits (i : Nat) := (d.node i >>> 27)%4
def full (i : Nat) := (d.node i >>> 29)%4096

def Encodes (v : Frame) (q : Bool) :=
  let i := d.label v
  let j := d.label (step v q)
  (i<279 → j<279 ∧ d.full i=key v ∧ d.bits i=read v ∧
      d.rev i=d.label v.swap ∧ d.hop i q=j) ∧
    (279≤i → j<i)

instance (v : Frame) (q : Bool) : Decidable (d.Encodes v q) := by
  unfold Encodes
  infer_instance

def Known := ∀x y : Block,∀q : Bool,d.Encodes (x,y) q

def line (i : Nat) := (d.ranks (i/31) >>> (1674*(i%31))) % 2^1674
def height (i j : Nat) := (d.line i >>> (6*j))%64

def track (i j : Nat) := d.bits i ^^^ d.bits j

def forward (i j a b : Nat) :=
  d.track i j=d.track a b → d.height i j≤d.height a b
instance (i j a b : Nat) : Decidable (d.forward i j a b) := by
  unfold forward
  infer_instance

def Constrains (i j : Nat) : Prop :=
  d.track i j=0 ∨ d.track i j=3 →
    (i=j ∨ d.height i j≠d.height (d.rev i) (d.rev j)) ∧
    d.forward i j (d.left i) (d.left j) ∧
    d.forward i j (d.left i) (d.right j) ∧
    d.forward i j (d.right i) (d.left j) ∧
    d.forward i j (d.right i) (d.right j)

instance (i j : Nat) : Decidable (d.Constrains i j) := by
  unfold Constrains
  infer_instance

def Rows (k : Nat) := ∀a : Fin 31,∀b : Fin 279,d.Constrains (31*k+a.val) b.val

end Data

end Rule30.WriteChain.Quartet.Signal
