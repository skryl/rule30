import Rule30.CompassBellHalfParity
import Rule30.CompassQueueHalfRace

/-!
A left-to-right scan of the original binary input. The transducer
keeps a four-way slot, a nine-way mode and one mark flag. The second
component of each output designates a token. The finite controller
receives only the outcome of the rendezvous test on those tokens.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Halve
open Queue.Half (hit target program power)

structure State where
  slot : Fin 4
  mode : Mode
  flag : Bool
  deriving DecidableEq

def unitAt (i : Fin 4) (b : Bool) : Option Bool :=
  if b then if i=0 then some false else if i=3 then some true else none else none

def update (m : Mode) : Option Bool → Mode × Bool
  | none => (m,false)
  | some c => feed m c

def next (s : State) (b : Bool) : State × Bool :=
  let r := update s.mode (unitAt s.slot b)
  (⟨s.slot+1,r.1,s.flag || (decide (s.slot=2) && b)⟩,r.2)

def start : State := ⟨0,.fresh,false⟩

/-- All unbounded work beyond the finite pass is represented by
the single yes-or-no event x. -/
def result (s : State) (x : Prop) : Prop :=
  s.flag=true ∨
    if s.slot=0 then (allow false s.mode≠true ∨ x)
    else if s.slot=2 then (allow true s.mode≠true ∨ x)
    else seenA s.mode=true

def run (s : State) : Bits → State × Nat
  | [] => (s,0)
  | b::w =>
    let v := next s b
    let t := run v.1 w
    (t.1,v.2.toNat+t.2)

def atEnd (i : Fin 4) (a : Bool) (u : Bits) : State := ⟨i,(count u).1,a⟩

def interior (n : Nat) := 0<n ∧ ¬power n

private theorem reject (z : Tally) (p : Bool) :
    ¬ok p z ↔ allow p z.1≠true ∨ interior z.2 := by
  unfold ok interior
  by_cases a : allow p z.1=true
  · simp [a,Nat.pos_iff_ne_zero]
  simp [a]

theorem stop (i : Fin 4) (a : Bool) (u : Bits) :
    (a=true ∨ marks i u) ↔ result (atEnd i a u) (interior (count u).2) := by
  simp only [atEnd,result]
  apply or_congr Iff.rfl
  by_cases e : i=0
  · rw [if_pos e,e,←reject,←phase0];exact ⟨fun h n => n h,Classical.byContradiction⟩
  rw [if_neg e]
  by_cases f : i=2
  · rw [if_pos f,f,←reject,←phase2];exact ⟨fun h n => n h,Classical.byContradiction⟩
  rw [if_neg f,(counted u).present]
  have h : i=1 ∨ i=3 := by omega
  rcases h with rfl|rfl
  · exact one _
  exact three _

theorem literal (i : Fin 4) (b : Bool) : emit i b=expand (unitAt i b).toList := by
  decide +revert

private theorem propagate (i : Fin 4) (u : Bits) (a b : Bool) :
    (next (atEnd i a u) b).1=
        atEnd (i+1) (a || (decide (i=2) && b)) (u++(unitAt i b).toList) ∧
    (count (u++(unitAt i b).toList)).2=
        (count u).2+(next (atEnd i a u) b).2.toNat := by
  simp only [next,atEnd]
  cases unitAt i b with
  | none => simp [update]
  | some c => simp [more,add,update]

theorem scan (i : Fin 4) (u : Bits) (a : Bool) (w : Bits) :
    (a=true ∨ hit i (w++expand u)) ↔
      let r := run (atEnd i a u) w
      result r.1 (interior ((count u).2+r.2)) := by
  induction w generalizing i u a with
  | nil => exact stop i a u
  | cons b w ih =>
    obtain ⟨st,len⟩ := propagate i u a b
    rw [List.cons_append,read,literal,List.append_assoc,←attach,←or_assoc]
    have l : (a=true ∨ i=2 ∧ b=true) ↔ (a || (decide (i=2) && b))=true := by simp
    rw [l,ih,len]
    simp only [run,st,Nat.add_assoc]

theorem allInputs (w : Bits) :
    Halts CTS.next target.marked (CTS.initial program w) ↔
      result (run start w).1 (interior (run start w).2) := by
  have e := scan 0 [] false w
  simpa only [Bool.false_eq_true,false_or,expand,List.append_nil,
    show (count []).2=0 from rfl,Nat.zero_add] using e

end Rule30.Rotor.Front.Pair.Compass.Bell.Halve
