import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicStoreFlowHalfSix

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Equal-length programs for exchanging any two counts or merging one named count into another. Each of the 432 input cases is checked directly.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Trio

variable {u v z : Trace} {w y : Tape → Tape} {m l j : Nat}

namespace Logic

variable {α : Type}

namespace Store

namespace Flow

namespace Half.Six

abbrev Word := List Cmd
abbrev Table := Point → Point

def act : Word → Table
  | [],a => a
  | c::w,a => act w (c.act a)

def script : Word → Tape → Tape
  | [],s => s
  | c::w,s => load c (script w s)

theorem compose (u v : Word) (a : Point) : act (u++v) a=act v (act u a) := by
  induction u generalizing a with
  | nil => rfl
  | cons c u ih => rw [List.cons_append,act,act,ih]

theorem drive (w : Word) (a : Point) (hn : 2≤n) (h : Running x n a.val false)
    (d : drop x n=script w s) :
    Running (steps x (4043*w.length)) (n+6148*w.length) (act w a).val false ∧
    drop (steps x (4043*w.length)) (n+6148*w.length)=s := by
  induction w generalizing x n a with
  | nil => exact ⟨h,d⟩
  | cons c w ih =>
    rw [script] at d
    obtain ⟨u,q⟩ := run c a hn h d
    rw [act,List.length_cons,Nat.mul_succ,Nat.mul_succ,Nat.add_comm _ 4043,
      Nat.add_comm _ 6148,steps_add,←Nat.add_assoc]
    exact ih _ (by omega) u q

def unpack : Nat → Nat → Word
  | 0,_ => []
  | j+1,v =>
    let c : Cmd := match v%4 with
      | 0 => .right
      | 1 => .flip
      | 2 => .mix
      | _ => .merge
    c::unpack j (v/4)

theorem length (j v : Nat) : (unpack j v).length=j := by
  induction j generalizing v with
  | zero => rfl
  | succ j ih => simp [unpack,ih]

def swapCodes : Array Nat := #[
  0x10410,0x10810,0x250a0,0x4204,0x20220,0x208a0,
  0x10810,0x10410,0x21210,0x148a0,0x22820,0x14490,
  0x250a0,0x21210,0x10410,0x8a08,0x20410,0x6114,
  0x4204,0x148a0,0x8a08,0x10410,0x25250,0x22080,
  0x20220,0x22820,0x20410,0x25250,0x10410,0x18450,
  0x208a0,0x14490,0x6114,0x22080,0x18450,0x10410]

def swapWord (x y : Point) := unpack 9 (swapCodes[6*x.val+y.val]?.getD 0)

def mergeCodes : Array Nat := #[
  0x0,0xa06d90,0x83a220,0x85c220,0x435810,0x6041c0,
  0x80d0a0,0x0,0x423a10,0x11d484,0x425c10,0x23a104,
  0x6ca220,0x475210,0x0,0x970410,0x352450,0x8e8410,
  0x912d20,0x517184,0x904c40,0x0,0x523a50,0x50c604,
  0xac5810,0xd40d40,0x63a450,0xd49140,0x0,0xd0e080,
  0x5121c0,0x701810,0x535850,0x1c0604,0x513180,0x0]

def mergeWord (x y : Point) := unpack 12 (mergeCodes[6*x.val+y.val]?.getD 0)

def swap (x y a : Point) := if a=x then y else if a=y then x else a
def merge (x y a : Point) := if a=x then y else a

theorem exchange (x y a : Point) : act (swapWord x y) a=swap x y a := by
  decide +revert +kernel

theorem identify (x y a : Point) : act (mergeWord x y) a=merge x y a := by
  decide +revert +kernel

end Half.Six

end Flow

end Store

end Logic

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
