import Rule30.LampStopBorrowToggleContactOctetFieldRollStage

/-!
Each sequence of sixteen lanes describes a complete control cycle.
The three cells farther west are a two-bit register and a new output.
The certificate starts the output low. Left permutivity will handle
an arbitrary initial output bit.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field.Control.Roll
open Ruler (frame)
open Packet (Has)
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 8500

structure Data where
  x : Bool
  y : Bool
  b : Bool
  l : Bool
  h : Bool
  z : Bool
deriving DecidableEq

def Data.gate (p : Data) := !(p.x || p.y)
def Data.extra (p : Data) :=
  if p.gate then (if p.b then p.l ^^ p.h else !p.h)
  else !(p.l ^^ (p.b && p.y) ^^ (p.h && p.x && p.y))
def Data.next (p : Data) : Data :=
  ⟨p.x,p.y,p.b ^^ p.gate,p.l ^^ p.gate,
    p.h ^^ (!p.gate || (p.l == p.b)),p.z ^^ p.extra⟩
def Data.bits (p : Data) :=
  p.z.toNat+2*p.h.toNat+4*p.l.toNat+8*p.b.toNat+48+64*p.gate.toNat+
    128*(p.x ^^ p.y).toNat+256*p.y.toNat+1536
def Data.lane (p : Data) :=
  16*(16*p.x.toNat+8*p.y.toNat+4*p.b.toNat+2*p.l.toNat+p.h.toNat)
def Data.clean (p : Data) := {p with z:=false}
def Fits (x : Row) (p : Data) := Ready x ∧ Has x (-3) 12 p.bits
def slice (v r : Nat) := (v >>> offset r)%2^12

private theorem joined : ∀r : Fin 512,r.val%16<15 →
    slice (block 128) r.val=slice (block 0) (r.val+1) := by
  decide +kernel

private theorem output : ∀x y b l h : Bool,
    let p : Data := ⟨x,y,b,l,h,false⟩
    p.lane%16=0 ∧ p.lane+15<512 ∧
    slice (block 0) p.lane=p.bits ∧ slice (block 128) (p.lane+15)=p.next.bits := by
  decide +kernel

private theorem header : ∀i:Fin 212,
    (block 0).testBit i.val=Endless.stock (9+↑i.val) := by decide +kernel

variable {x : Row} {r n v : Nat} {p : Data}

theorem Lane.slice (a : Lane x r v) : Has x (-3) 12 (Roll.slice v r) := by
  intro i l
  rw [Roll.slice,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and,
    Nat.testBit_shiftRight,a.body _ l]

theorem enter (h : Ready x) (l : r<512) (a : Has x (-3) 12 (slice (block 0) r)) :
    Lane x r (block 0) := by
  refine ⟨l,?_,?_,?_⟩
  · intro i g
    rw [h _ (by omega),h _ (by omega),Endless.stock,Endless.stock,
      if_neg (by omega),if_neg (by omega),
      show (i+20-201).toNat%20=(i-201).toNat%20 by omega]
  · intro i u
    rw [h _ (by omega)]
    exact header ⟨i,u⟩
  intro i u
  have w := a i u
  rw [slice,Nat.testBit_mod_two_pow,decide_eq_true u,Bool.true_and,Nat.testBit_shiftRight] at w
  exact w

theorem path (h : Ready x) (l : r%16=0) (q : r+15<512)
    (a : Has x (-3) 12 (slice (block 0) r)) (u : n<16) :
    Lane (frame x (12288*n)) (r+n) (block 0) := by
  induction n with
  | zero =>
    rw [Nat.mul_zero,Ruler.origin,Nat.add_zero];exact enter h (by omega) a
  | succ n ih =>
    have e := (ih (by omega)).pass (k:=128) (by decide) |>.slice
    rw [show 96*128=12288 by rfl,←Ruler.add,←Nat.mul_succ] at e
    have g : slice (block 128) (r+n)=slice (block 0) (r+n+1) :=
      joined ⟨r+n,by omega⟩ (by simp only;omega)
    rw [g,Nat.add_assoc] at e
    exact enter (fun i w=>(h.returned _ _ w).trans (h _ w)) (by omega) e

theorem cleared (h : Fits x p.clean) :
    Fits (frame x cycle) p.clean.next := by
  obtain ⟨l,q,e,g⟩ := output p.x p.y p.b p.l p.h
  have a := h.2
  rw [show p.clean.bits=slice (block 0) p.clean.lane from e.symm] at a
  have t := (path h.1 l q a (n:=15) (by decide)).pass (k:=128) (by decide) |>.slice
  rw [←Ruler.add, show 12288*15+96*128=cycle by rfl] at t
  refine ⟨fun i u=>(h.1.returned 16 _ u).trans (h.1 _ u),?_⟩
  rw [show p.clean.next.bits=slice (block 128) (p.clean.lane+15) from g.symm]
  exact t

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Octet.Wide.Chain.Field.Control.Roll
