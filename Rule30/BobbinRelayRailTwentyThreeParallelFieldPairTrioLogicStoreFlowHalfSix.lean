import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicStoreFlowHalfRot

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Four arithmetic commands acting on the six counts. Three rotate or rearrange and the last merges one pair. Every command has the same duration and width.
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

abbrev Point := Fin 6

inductive Cmd where
  | right
  | flip
  | mix
  | merge
  deriving DecidableEq,Repr,BEq

def offsets : Cmd → Bits → Fin 4
  | .right,p => if p.2 then 3 else 0
  | .flip,p => if p.2 then 0 else 3
  | .mix,p => if p.1 then (if p.2 then 2 else 1) else (if p.2 then 0 else 3)
  | .merge,p => if p.1 then 1 else (if p.2 then 0 else 3)

def Cmd.act (c : Cmd) (a : Point) : Point :=
  ⟨a.val/2+(offsets c (code a.val)).val,by omega⟩

theorem right (a : Point) : (Cmd.right.act a).val=rotate a.val false := by
  decide +revert +kernel

theorem flip (a : Point) : (Cmd.flip.act a).val=rotate a.val true := by
  decide +revert +kernel

def unspin (p : Bits) := (!p.2,p.1)
def spin := Meter.spin true

theorem inverse (p : Bits) : unspin (spin p)=p := by simp [unspin,spin,Meter.spin]

def pulse (f : Bits → Fin 4) (j : Nat) : Meter.Key :=
  ⟨true,fun p => if j<(f p).val then 2 else 1⟩

def amt (f : Bits → Fin 4) (j : Nat) (p : Bits) : Nat :=
  if j<(f p).val then 1 else 0

theorem one (f : Bits → Fin 4) (j : Nat) (hn : 2≤n) (h : Meter.State x n i p)
    (d : drop x n=(pulse f j).load s) :
    Meter.State (steps x 1212) (n+1854) (i+amt f j p) (spin p) ∧
      drop (steps x 1212) (n+1854)=s := by
  have l : (pulse f j).ok p i := by
    simp only [Meter.Key.ok,pulse]
    split <;> simp
  have g := (pulse f j).step hn h d l
  have e : (pulse f j).update p i=i+amt f j p := by
    simp only [Meter.Key.update,pulse,amt]
    split <;> simp <;> omega
  rw [e] at g
  exact g

def add (f : Bits → Fin 4) (s : Tape) :=
  (pulse f 0).load ((pulse (f ∘ unspin) 1).load ((pulse (f ∘ unspin ∘ unspin) 2).load s))

theorem addAll (f : Bits → Fin 4) (hn : 2≤n) (h : Meter.State x n i p)
    (d : drop x n=add f s) :
    Meter.State (steps x 3636) (n+5562) (i+(f p).val) (spin (spin (spin p))) ∧
      drop (steps x 3636) (n+5562)=s := by
  rw [add] at d
  obtain ⟨u,v⟩ := one f 0 hn h d
  obtain ⟨e,t⟩ := one (f ∘ unspin) 1 (by omega) u v
  have q := one (f ∘ unspin ∘ unspin) 2 (by omega) e t
  rw [←steps_add,←steps_add] at q
  have a : i+amt f 0 p+amt (f ∘ unspin) 1 (spin p)+
      amt (f ∘ unspin ∘ unspin) 2 (spin (spin p))=i+(f p).val := by
    simp only [amt,Function.comp_apply,inverse]
    split <;> split <;> split <;> omega
  rw [a] at q
  exact q

def load (c : Cmd) (s : Tape) :=
  gate (add (offsets c) (Project.select (fun _ => false) (reserve 14 s)))

theorem finish (hn : 2≤n) (h : Meter.State x n i p)
    (d : drop x n=Project.select (fun _ => false) (reserve 14 s)) :
    Running (steps x 168) (n+254) i false ∧ drop (steps x 168) (n+254)=s := by
  obtain ⟨q,e⟩ := Project.raw (fun _ => false) hn h d
  rw [Nat.add_comm i 14] at q
  have r : trace (steps x 168) (n+254) 168=stack 14 := q.pulses.split.1
  exact ⟨q.delay,by rw [Repeat.before,r,e,reserve,Repeat.packed]⟩

theorem run (c : Cmd) (a : Point) (hn : 2≤n) (h : Running x n a.val false)
    (d : drop x n=load c s) :
    Running (steps x 4043) (n+6148) (c.act a).val false ∧
      drop (steps x 4043) (n+6148)=s := by
  rw [load] at d
  obtain ⟨u,t⟩ := divide (by omega) hn h d
  obtain ⟨p,g⟩ := addAll (offsets c) (by omega) u t
  have z := finish (by omega) p g
  rw [←steps_add,←steps_add] at z
  exact z

end Half.Six

end Flow

end Store

end Logic

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
