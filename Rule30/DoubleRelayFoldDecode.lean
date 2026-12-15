import Rule30.DoubleRelayFoldMarks

/-!
Finish decoding an arbitrary instruction boundary. Fill consumed
positions with zeros. During the last instruction of a remainder
block the low bias is already in the live bit. During the last
instruction of an X record the live bit is complemented.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold
open Wire (Tape flow low)

def phase (n : Nat) := (2+4*n)%5
def restore (k : Part) (i : Nat) (q : Bool) :=
  match k with
  | .credit _ _ => if i=4 then !q else q
  | _ => q
def parseAt (ds : Tape) (q : Bool) (i : Nat) :=
  let j := (marks (List.replicate i 0++ds)).code
  j.during (restore j i q) i
def parse (ds : Tape) (q : Bool) := parseAt ds q (phase ds.length)

namespace Part

def suffix (k : Part) (i : Nat) := k.block.drop i++k.rest
def gate (k : Part) (q : Bool) (i : Nat) := flow (k.block.take i) q

theorem levelPhase (n : Nat) : (levels n).length%5=2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n=0
    · rw [h,zero];rfl
    have := ih (n/2) (by omega)
    rw [positive _ (by omega),copiesLength,front,sliceLength,show back.length=5 by rfl]
    omega

theorem clock (k : Part) : k.tape.length%5=2 := by
  cases k with
  | debit a n b =>
    rw [tape,sliceLength];have := levelPhase (a+n);omega
  | credit r h =>
    rw [tape,copiesLength,front,sliceLength,show back.length=5 by rfl]
    have := levelPhase ((r+1+h)/2);omega
  | finish => rfl

variable {k : Part} {i : Nat} (q : Bool)

theorem position (e : i<k.steps) : phase (k.suffix i).length=i := by
  have p := k.clock
  rw [k.split,List.length_append,k.length] at p
  have t : k.steps≤5 := by cases k <;> simp [steps]
  rw [suffix,List.length_append,List.length_drop,k.length,phase];omega

theorem early (e : i<k.steps) (l : i<4) :
    k.block.take i=List.replicate i 0 := by
  cases k with
  | debit a n b =>
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl <;>
      cases n <;> rfl
  | credit r h => rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl <;> rfl
  | finish =>
    rw [steps] at e
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> rfl

theorem frontRead (e : i<k.steps) (l : i<4) :
    parseAt (k.suffix i) (k.gate q i) i=k.during q i := by
  have g : k.gate q i=q := by rw [gate,early e l,Wire.neutral]
  rw [parseAt,g,suffix,←early e l,←List.append_assoc,List.take_append_drop,←k.split]
  simp only [recover]
  have r : restore k i q=q := by cases k <;> simp [restore,show i≠4 by omega]
  rw [r]

theorem tailRead (e : 4<k.steps) :
    parseAt (k.suffix 4) (k.gate q 4) 4=k.during q 4 := by
  cases k with
  | finish => rw [steps] at e;omega
  | credit r h =>
    have p : marks (List.replicate 4 0++(credit r h).suffix 4)=marks (credit r h).tape := by
      rw [(credit r h).split]
      rfl
    rw [parseAt,p]
    simp only [recover]
    have u : restore (credit r h) 4 ((credit r h).gate q 4)=q := by cases q <;> rfl
    rw [u]
  | debit a n b =>
    cases n with
    | succ n =>
      have p : List.replicate 4 0++(debit a (n+1) b).suffix 4=(debit a (n+1) b).tape := by
        rw [(debit a (n+1) b).split];rfl
      rw [parseAt,p]
      simp only [recover]
      cases q <;> rfl
    | zero =>
      have p : List.replicate 4 0++(debit a 0 b).suffix 4=(debit a 0 false).tape := by
        rw [(debit a 0 false).split];rfl
      rw [parseAt,p]
      simp only [recover]
      cases b <;> cases q <;> rfl

theorem decode (e : i<k.steps) : parse (k.suffix i) (k.gate q i)=k.during q i := by
  rw [parse,position e]
  by_cases h : i<4
  · exact frontRead q e h
  have t : k.steps≤5 := by cases k <;> simp [steps]
  have v : i=4 := by omega
  subst i;exact tailRead q e

end Part
end Rule30.Two.Feedback.Five.Watch.Fold
