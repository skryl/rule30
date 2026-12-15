import Rule30.CompassBellHalfQuiet

/-!
A finite transducer on the appendant units. In a word starting
with B every unit is a token. In a word starting with A, take
one token for each odd-numbered A in the initial run and one
per later B. A second change of letter invalidates both even
phases. The token count occurs only in the verification model.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Halve
open List (replicate)
open Queue.Half (power)

inductive Mode where
  | fresh | single | oddA | evenA | oddB | evenB | runB | tailA | bad
  deriving DecidableEq

def feed : Mode → Bool → Mode × Bool
  | .fresh, false => (.single,true)
  | .fresh, true => (.runB,true)
  | .single, false | .oddA, false => (.evenA,false)
  | .single, true | .oddA, true => (.oddB,true)
  | .evenA, false => (.oddA,true)
  | .evenA, true => (.evenB,true)
  | .oddB, true => (.oddB,true)
  | .evenB, true => (.evenB,true)
  | .runB, true => (.runB,true)
  | .runB, false | .tailA, false => (.tailA,true)
  | _, _ => (.bad,false)

def allow : Bool → Mode → Bool
  | _, .fresh | _, .single => true
  | false, .evenA | false, .evenB | false, .runB | false, .tailA => true
  | true, .oddA | true, .oddB => true
  | _, _ => false

def seenA : Mode → Bool
  | .fresh | .runB => false
  | _ => true

abbrev Tally := Mode × Nat

def add (s : Tally) (b : Bool) : Tally :=
  let r := feed s.1 b
  (r.1,s.2+r.2.toNat)

def zero : Tally := (.fresh,0)
def count (w : Bits) := w.foldl add zero
def ok (pending : Bool) (s : Tally) := allow pending s.1=true ∧ (s.2=0 ∨ power s.2)

theorem more (w : Bits) (b : Bool) : count (w++[b])=add (count w) b := by
  rw [count,List.foldl_append];rfl

inductive Fits : Bits → Tally → Prop
  | nil : Fits [] (.fresh,0)
  | one : Fits [false] (.single,1)
  | even (i) : 0<i → Fits (replicate (2*i) false) (.evenA,i)
  | odd (i) : 0<i → Fits (replicate (2*i+1) false) (.oddA,i+1)
  | ab (i j) : 0<i → 0<j →
      Fits (replicate (2*i) false++replicate j true) (.evenB,i+j)
  | oddB (i j) : 0<j →
      Fits (replicate (2*i+1) false++replicate j true) (.oddB,i+1+j)
  | bs (i) : 0<i → Fits (replicate i true) (.runB,i)
  | ba (i j) : 0<i → 0<j →
      Fits (replicate i true++replicate j false) (.tailA,i+j)
  | bad (w : Bits) (k) : false∈w → Fits w (.bad,k)

variable {s : Tally} {w : Bits}

theorem Fits.step (h : Fits w s) (b : Bool) : Fits (w++[b]) (add s b) := by
  cases h with
  | nil =>
    cases b
    · exact .one
    exact .bs 1 (by decide)
  | one =>
    cases b
    · exact .even 1 (by decide)
    exact .oddB 0 1 (by decide)
  | even i a =>
    cases b
    · rw [←List.replicate_succ']
      exact .odd i a
    exact .ab i 1 a (by decide)
  | odd i a =>
    cases b
    · rw [←List.replicate_succ',show 2*i+1+1=2*(i+1) by omega]
      exact .even (i+1) (by omega)
    exact .oddB i 1 (by decide)
  | ab i j a b' =>
    cases b
    · exact .bad _ _ (by simp)
    rw [List.append_assoc,←List.replicate_succ']
    exact .ab i (j+1) a (by omega)
  | oddB i j a =>
    cases b
    · exact .bad _ _ (by simp)
    rw [List.append_assoc,←List.replicate_succ']
    exact .oddB i (j+1) (by omega)
  | bs i a =>
    cases b
    · exact .ba i 1 a (by decide)
    rw [←List.replicate_succ']
    exact .bs (i+1) (by omega)
  | ba i j a b' =>
    cases b
    · rw [List.append_assoc,←List.replicate_succ']
      exact .ba i (j+1) a (by omega)
    exact .bad _ _ (by simp [List.mem_replicate,Nat.ne_of_gt b'])
  | bad w k a =>
    cases b <;> exact .bad _ _ (List.mem_append_left _ a)

theorem Fits.follow (v : Bits) (h : Fits w s) : Fits (w++v) (v.foldl add s) := by
  induction v generalizing w s with
  | nil => simpa
  | cons b v ih =>
    rw [List.foldl_cons,show w++b::v=w++[b]++v by simp]
    exact ih (h.step b)

theorem counted (w : Bits) : Fits w (count w) := Fits.follow w Fits.nil

theorem Fits.present (h : Fits w s) : seenA s.1=true ↔ false∈w := by
  cases h <;> simp_all [seenA,List.mem_replicate] <;> omega

theorem Fits.zero (h : Fits w s) (a : ok false s) : Quiet w := by
  cases h <;> simp [ok,allow] at a
  case nil => exact .nil
  case one => exact .ba 0 1 ⟨0,rfl⟩
  case even i b =>
    have p := a.resolve_left (by omega)
    simpa using Quiet.ab i 0 p
  case ab i j _ _ => exact .ab i j (a.resolve_left (by omega))
  case bs i _ => simpa using Quiet.ba i 0 (a.resolve_left (by omega))
  case ba i j _ _ => exact .ba i j (a.resolve_left (by omega))

theorem Fits.two (h : Fits w s) (a : ok true s) : Quiet (false::w) := by
  cases h <;> simp [ok,allow] at a
  case nil => exact .ba 0 1 ⟨0,rfl⟩
  case one => exact .ab 1 0 ⟨0,rfl⟩
  case odd i _ =>
    have g := Quiet.ab (i+1) 0 a
    rw [Nat.mul_succ,List.replicate_succ,List.replicate_zero,List.append_nil] at g
    exact g
  case oddB i j _ =>
    have g := Quiet.ab (i+1) j a
    rw [Nat.mul_succ,List.replicate_succ,List.cons_append] at g
    exact g

end Rule30.Rotor.Front.Pair.Compass.Bell.Halve
