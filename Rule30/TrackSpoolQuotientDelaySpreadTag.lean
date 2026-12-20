import Rule30.TrackSpoolQuotientDelaySpreadMark
import Rule30.TrackSpoolQuotientDelayOrderDecode

/-!
Each command reserves an enable cell and a group of payload cells.
Every 1 in the input chooses the entire corresponding group by adding
one fixed weight, irrespective of appendant length. The low bit of the
first weight also goes to the outgoing pulse. It is not part of the
storage charge. Empty appendants and runs of zeros need no decoding
convention beyond the enable bit.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Spread
open LampStop.Octave.Half
open HiddenTile HiddenFollow.Phase Arithmetic
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5500
open Order (Word)

def record (a : Word) (b : Bool) : Word :=
  if b then true::a else List.replicate (a.length+1) false

def entries (p : CTS.Program) (i : Fin p.size) : Word → Word
  | [] => []
  | b::w => record (p.rules i) b ++ entries p (Tag.next (p:=p) i) w

def width (p : CTS.Program) (i : Fin p.size) : Nat → Nat
  | 0 => 0
  | n+1 => ((p.rules i).length+1) + width p (Tag.next (p:=p) i) n

theorem length (a : Word) (b : Bool) : (record a b).length=a.length+1 := by
  cases b <;> simp [record]

theorem space {p : CTS.Program} (i : Fin p.size) (w : Word) :
    (entries p i w).length=width p i w.length := by
  induction w generalizing i with
  | nil => rfl
  | cons b w ih =>
    rw [entries,List.length_append,length,ih,List.length_cons,width]

namespace Layout

def load (l : Layout) (p : CTS.Program) (i : Fin p.size) (s : Nat) (q : Bool) : Word → Code
  | [] => []
  | b::w => (q.toNat+2*l.pack s (true::p.rules i),!b)::
      load l p (Tag.next (p:=p) i) (s+((p.rules i).length+1)) false w

def weights (l : Layout) (p : CTS.Program) (i : Fin p.size) (s : Nat) (q : Bool) : Nat → List Nat
  | 0 => []
  | n+1 => (q.toNat+2*l.pack s (true::p.rules i))::
      weights l p (Tag.next (p:=p) i) (s+((p.rules i).length+1)) false n

variable (l : Layout)

theorem joined (s : Nat) (u v : Word) :
    l.pack s (u++v)=l.pack s u+l.pack (s+u.length) v := by
  induction u generalizing s with
  | nil => simp [pack]
  | cons b w ih =>
    rw [List.cons_append,pack,ih,pack,List.length_cons,
      show s+1+w.length=s+(w.length+1) by omega,Nat.add_assoc (l.part s b)]

theorem zeros (n s : Nat) : l.pack s (List.replicate n false)=0 := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,pack,ih];rfl

variable {p : CTS.Program} (i : Fin p.size) (w : Word) (s : Nat) (q : Bool)

theorem fixed : (l.load p i s q w).map Prod.fst=l.weights p i s q w.length ∧
    (l.load p i s q w).map Prod.snd=w.map Bool.not := by
  induction w generalizing i s q with
  | nil => exact ⟨rfl,rfl⟩
  | cons b w ih =>
    obtain ⟨e,f⟩ := ih (Tag.next (p:=p) i) (s+((p.rules i).length+1)) false
    rw [load,List.map_cons,List.map_cons,List.map_cons,List.length_cons,weights,e,f]
    exact ⟨rfl,rfl⟩

theorem cost :
    Pace.Halve.value (l.load p i s q w)=
      (q && w.headD false).toNat+2*l.pack s (entries p i w) := by
  induction w generalizing i s q with
  | nil => simp [Pace.Halve.value,load,entries,sum,bound,pack]
  | cons b w ih =>
    let j := Tag.next (p:=p) i
    let t := s+((p.rules i).length+1)
    have e := ih j t false
    have f := fit (l.load p j t false w)
    unfold Pace.Halve.value at *
    rw [load,bound,sum,entries,l.joined,length]
    unfold j t at *
    simp only [Bool.false_and,Bool.toNat_false,Nat.zero_add] at e
    cases b <;> simp [record,l.zeros] <;> omega

theorem quotient :
    Pace.Halve.value (l.load p i 0 true w)/2=l.pack 0 (entries p i w) := by
  rw [l.cost,Bool.true_and]
  cases w.headD false <;> simp <;> omega

end Layout
end Rule30.TrackSpool.Quotient.Delay.Spread
