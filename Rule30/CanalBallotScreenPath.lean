import Rule30.CanalBallotScreenFacts

/-! A common four-step route through progressively narrower apertures.
Only the transitions on the indicated western half-lines are constrained. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Screen

open Repetition (Receipt)
variable {y : Nat → Row} {b : Int} {s : Nat}
set_option Elab.async false

theorem accept (h : Seen (y s) b 11 85 initial) (p : Keep y s 63 (b+85)) :
    Clear y s 63 b ∧ Seen (y (s+63)) b 74 67 first :=
  transmit p h.1 (d:=before) ⟨47,by decide,h.2⟩ load

theorem read (h : Seen (y s) b 74 67 first) (p : Keep y s 23 (b+67)) :
    Clear y s 23 b ∧ Seen (y (s+23)) b 97 56 second :=
  transmit p h.1 (d:=left) ⟨47,by decide,h.2⟩ write

theorem collect (h : Seen (y s) b 97 56 second) (p : Keep y s 34 (b+56)) :
    Clear y s 34 b ∧ Seen (y (s+34)) b 131 44 shared :=
  transmit p h.1 (d:=right) ⟨34,by decide,h.2⟩ settle

theorem send (h : Seen (y s) b 131 44 shared) (p : Keep y s 101 (b+44)) :
    Clear y s 101 b ∧ Pulse (y (s+101)) b := by
  obtain ⟨r,l,v⟩ := transmit p h.1 (d:=entrance) ⟨7,by decide,h.2⟩ emit
  exact ⟨r,l.phase (by decide),v⟩

theorem localContact (h : Seen (y s) b 131 43 shared) (p : Keep y s 101 (b+43)) :
    Clear y s 101 b ∧ hit (y (s+101)) b := by
  obtain ⟨r,l,v⟩ := transmit p h.1 (d:=short) ⟨15,by decide,h.2⟩ report
  exact ⟨r,l.current,by simpa only [Int.natCast_zero,Int.add_zero] using
    (v 0 (by decide)).symm⟩

def Protected (y : Nat → Row) (b : Int) :=
  Keep y 0 63 (b+85) ∧ Keep y 63 23 (b+67) ∧
  Keep y 86 34 (b+56) ∧ Keep y 120 101 (b+44)

theorem phase (h : Seen (y 0) b 11 85 initial) (p : Protected y b) :
    Seen (y 63) b 74 67 first ∧ Seen (y 86) b 97 56 second ∧
    Seen (y 120) b 131 44 shared ∧ Receipt y b 221 := by
  obtain ⟨a,f⟩ := accept h p.1
  obtain ⟨d,g⟩ := read f p.2.1
  obtain ⟨e,z⟩ := collect g p.2.2.1
  obtain ⟨r,v⟩ := send z p.2.2.2
  have c : Clear y 0 221 b := ((a.append d).append e).append r
  refine ⟨f,g,z,v,fun n i l => ?_⟩
  simpa only [Nat.zero_add] using c i l n

theorem generated (h : Seen (y 0) b 11 85 initial) (p : Protected y b) :
    y 63 (b+50)=true ∧ y 86 (b+44)=true := by
  obtain ⟨f,g,_⟩ := phase h p
  constructor
  · rw [show b+50=b+1+↑(49:Nat) by omega,←f.2 49 (by decide)]
    decide
  rw [show b+44=b+1+↑(43:Nat) by omega,←g.2 43 (by decide)]
  decide

theorem forward (h : Receipt y b s) (p : Keep y s 129 (b+16)) :
    Receipt y (b-41) (s+129) := by
  have k : Keep y s 129 (b-41+↑start.width) := by
    rw [show b-41+↑start.width=b+16 by change b-41+(57:Int)=_;omega]
    exact p
  obtain ⟨r,l,v⟩ := transmit k h.arrived.1.west h.arrived.ready move
  refine ⟨⟨l.phase (by decide),v⟩,?_⟩
  intro n t q
  by_cases a : t<s
  · rw [show b-41-41*↑n=b-41*↑(n+1:Nat) by omega]
    exact h.early _ _ a
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt a)
  exact r i (by omega) n

def Corridor (y : Nat → Row) (b : Int) (s : Nat) :=
  ∀ i : Nat, Keep y (s+129*i) 129 (b-41*↑i+16)

theorem carry (h : Receipt y b s) (f : Corridor y b s) (i : Nat) :
    Receipt y (b-41*↑i) (s+129*i) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [show b-41*↑(i+1:Nat)=b-41*↑i-41 by omega,show s+129*(i+1)=s+129*i+129 by omega]
    exact forward ih (f i)

theorem launch (h : Seen (y 0) b 11 85 initial)
    (p : Protected y b) (f : Corridor y b 221) (i : Nat) :
    Receipt y (b-41*↑i) (221+129*i) :=
  carry (phase h p).2.2.2 f i

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Screen
