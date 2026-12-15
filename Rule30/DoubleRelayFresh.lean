import Rule30.DoubleRelayAdmissionReach

/-!
Two independent singleton appends behind an older word. The two
control pairs (a,!a), (b,!b) each admit exactly one singleton,
through the rules 1 and 0. The resulting digits later control
the two admissions in the same cyclic source program.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh
open Serial (pop)

/-- Initial and regenerated older data may differ. The cyclic source
rules depend only on the regenerated word. -/
structure Supply where
  initial : Word
  later : Word
  same : initial.length=later.length

def old (s : Supply) (k : Nat) := if k=0 then s.initial else s.later
def rail (c : Bool) : Word := [c,!c]
def start (d : Word) (z : Bits) := rail z.1++(rail z.2++(d++[true]))
def granted (c : Bool) : Word := if c then [true] else []

def header (d : Word) (z : Bits) : Nat → Word
  | 0 => start d z
  | 1 => (!z.1)::(rail z.2++((d++[true])++granted z.1))
  | 2 => rail z.2++(d++[true,z.1])
  | 3 => (!z.2)::((d++[true,z.1])++granted z.2)
  | _ => d++[true,z.1,z.2]

def gateRule (i : Nat) : Word := if i%2=0 then [true] else [false]
def again (m : Word) (z : Bits) := start m (next z)
def issue (m : Word) (i : Nat) : Word :=
  if i=2 ∨ i=3 then [] else
    blanks (6-(payload (target i)).length)++again m (target i)
def body (m : Word) (z : Bits) (i : Nat) :=
  if i<(payload z).length then (payload z).drop i else blanks (6-i)++again m z

theorem old_length (s : Supply) (k : Nat) : (old s k).length=s.later.length := by
  rw [old];split
  · exact s.same
  rfl

theorem singleton (w : Word) (c : Bool) :
    pop [false] (pop [true] (rail c++w))=w++[c] := by
  cases c <;> simp [rail,pop]

theorem generated (d : Word) (z : Bits) :
    header d z 2=(rail z.2++(d++[true]))++[z.1] ∧
    header d z 4=(d++[true])++[z.1,z.2] := by
  simp [header,List.append_assoc]

theorem front (d : Word) (z : Bits) (i : Nat) (l : i<4) :
    pop (gateRule i) (header d z i)=header d z (i+1) ∧
      (header d z i).head?=some ([z.1,!z.1,z.2,!z.2][i]!) := by
  have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases z with ⟨a,b⟩
  rcases e with rfl|rfl|rfl|rfl <;> cases a <;> cases b <;>
    simp [header,start,gateRule,granted,rail,pop,List.append_assoc]

theorem bodyStart (m : Word) (z : Bits) : body m z 0=payload z := by
  rw [body,if_pos (by cases z;decide +revert)]
  rfl

theorem bodyEnd (m : Word) (z : Bits) : body m z 6=again m z := by
  rw [body,if_neg (Nat.not_lt.mpr (size z))];rfl

theorem arm (m : Word) (z : Bits) (i : Nat) (u : i<6) :
    pop (issue m i) (body m z i)=body m z (i+1) ∧
      (body m z i).head?=some (decide (z=target i)) := by
  have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases z with ⟨a,b⟩
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases a <;> cases b <;> exact ⟨rfl,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh
