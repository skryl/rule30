import Rule30.CompassBellCrestTempoFieldCarryRondoLine

/-! A fixed terminal Binary Queue receives the marker. The phase-zero instruction discards a one. Its table is ε followed by 0010. Both real taps are at physical site five, separated by two ticks. -/
namespace Rule30.ForwardLoom.Rondo
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Tower.Sentry
open Canal (Lower lay Stage crossing trace Pulse Off)
open Canal.Chime (Input key)
open Packet (Has)
open Watched.Control.Seven.Edge.Sound.Port (West)

open Fast (Clock)
open Canal.Chime (splice)

def terminal : CTS.Program := ⟨2,by decide,fun i => if i.val=0 then [] else [false,false,true,false]⟩
def shape := Fast.shape terminal
def raw := Fast.raw terminal

def tile (b : Int) := lay b 12 0x123
theorem top (b : Int) : Fast.Top (tile b) (b+1) 0x123 := Canal.upper _ _ _
theorem anchor (b : Int) : Lower (tile b) (b-41) 0 :=
  (Canal.lower b 12 0x123).west.phase (by decide)

def receiver (b : Int) : Clock where
  x := tile b
  d := b+7
  P := 2
  E := Binary.age 0 [true]
  B n := Canal.witness (b-41) (b+7) (2^(1+n))
  H := by
    have g := (top b).returns (k:=6) (P:=2) (by decide +kernel)
    rwa [show b+1+↑(6:Nat)=b+7 by omega] at g
  L := by
    intro i
    have p := (anchor b).changed (b+7) (1+i)
    rw [Nat.pow_add] at p ⊢
    exact p

theorem loaded (b : Int) : Binary.Loaded (receiver b) terminal := by
  have a : (List.ofFn fun i : Fin (Fast.raw terminal).length =>
      (0x123:Nat).testBit (6+i.val))=Fast.raw terminal := by decide +kernel
  apply Eq.trans _ a
  unfold Binary.table
  apply congrArg List.ofFn
  funext i
  rw [←top b]
  change tile b (b+7+↑i.val)=_
  congr 1;omega

theorem address (b : Int) : (receiver b).tap 1=b+5 ∧ (receiver b).tap 2=b+3 := by
  have h := (receiver b).locate ((top b).higher 4) 1 (by rw [show (receiver b).P=2 from rfl];decide +kernel)
  have l := (receiver b).locate ((top b).higher 2) 2 (by rw [show (receiver b).P=2 from rfl];decide +kernel)
  omega

variable {x : Row} {b : Int}

theorem east (a : Pulse x (b+41)) :
    Lower (run x 117) b 12 ∧ Has (run x 117) (b+1) 19 0x5fd23 := by
  obtain ⟨r,f⟩ := stage a (t:=117) (by decide)
  exact ⟨r.phase (by decide),low f (by decide +kernel)⟩

theorem reached (a : Pulse x (b+41)) :
    Carol.full (receiver b) (run x 117) 0 := by
  obtain ⟨p,q⟩ := east a
  have d : Has (run x 117) (b+1) 10 0x123 := q.replace (by decide) (by decide)
  rw [Carol.full,Clock.zero]
  change West (tile b) _ (b+7+3)
  rw [show b+7+3=b+↑(10:Nat) by omega]
  exact west p d

theorem past (a : Pulse x (b+41)) :
    Carol.same (receiver b) (Ruler.frame (run x 117) 2) 1 := by
  obtain ⟨p,q⟩ := east a
  have r := (west p q).move 2
  intro i l
  change i≤b+7 at l
  change Ruler.frame (tile b) 2 i=_
  by_cases g : i≤b
  · have d : Has (run x 117) (b+1) 10 0x123 := q.replace (by decide) (by decide)
    exact (west p d).move 2 (i+2) (by omega)
  refine Eq.trans ?_ (r (i+2) (by omega))
  obtain ⟨k,rfl⟩ : ∃ k : Nat,i=b+1+↑k := ⟨(i-b-1).toNat,by omega⟩
  change _=Ruler.frame (lay b 12 0x5fd23) 2 (b+1+↑k)
  have h : Fast.Top (lay b 12 0x5fd23) (b+1) 0x5fd23 := Canal.upper _ _ _
  rw [(top b).run,h.run]
  have m : ∀i : Fin 7,
      (Watched.Control.Motion.Vault.Ray.walk 0x123 2).testBit i.val=
      (Watched.Control.Motion.Vault.Ray.walk 0x5fd23 2).testBit i.val := by decide +kernel
  exact m ⟨k,by omega⟩

end Rule30.ForwardLoom.Rondo
