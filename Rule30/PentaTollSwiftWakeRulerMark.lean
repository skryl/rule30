import Rule30.PentaTollSwiftWakeRuler

/-!
A four-cell test on the second raw row recognizes precisely the
enabled targets. It rejects every other position, including packet
boundaries, holes and the edges of the finite input.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate
set_option Elab.async false
set_option maxHeartbeats 1700000

def mark (z : Int → Bool) (k : Int) :=
  z k=true ∧ z (k-5)=false ∧ z (k-6)=false ∧ z (k-7)=true

def result (w : Tape) := slot (seed w) 2

def present (p : Option Inputs) (s : Inputs → Bool) :=
  match p with | some a => s a | none => false

variable {w : Tape} {p : Inputs} {i r : Int}

private theorem localFive (w : Tape) (i r : Int) (l : 4≤r) (u : r<12) :
    result w (12*i+r)=
      (bits (w i) r ^^ (!(bits (w i) (r-1) ^^ bits (w i) (r-2)) &&
        (bits (w i) (r-3) || bits (w i) (r-4)))) := by
  rw [result,five,Int.add_sub_assoc,Int.add_sub_assoc,Int.add_sub_assoc,
    Int.add_sub_assoc,packet w i r (by omega) u,packet w i (r-1) (by omega) (by omega),
    packet w i (r-2) (by omega) (by omega),packet w i (r-3) (by omega) (by omega),
    packet w i (r-4) (by omega) (by omega)]

theorem strip (w : Tape) (i : Int) :
    result w (12*i+4)=(w i).isSome ∧
    result w (12*i+5)=false ∧ result w (12*i+6)=false ∧
    result w (12*i+7)=false ∧
    result w (12*i+8)=present (w i) Inputs.b ∧
    result w (12*i+9)=present (w i) Inputs.a ∧
    result w (12*i+10)=(w i).isSome ∧
    result w (12*i+11)=present (w i) Inputs.out := by
  rw [localFive w i 4 (by decide) (by decide),localFive w i 5 (by decide) (by decide),
    localFive w i 6 (by decide) (by decide),localFive w i 7 (by decide) (by decide),
    localFive w i 8 (by decide) (by decide),localFive w i 9 (by decide) (by decide),
    localFive w i 10 (by decide) (by decide),localFive w i 11 (by decide) (by decide)]
  cases w i with
  | none => decide
  | some p =>
    cases p with
    | mk a b c => cases a <;> cases b <;> cases c <;> decide

theorem border (h : w i=some p) :
    result w (12*i+2)=false ∧ result w (12*i+3)=true := by
  simp only [result,five,Int.add_sub_assoc,
    packet w i 2 (by decide) (by decide),packet w i 3 (by decide) (by decide),
    packet w i (2-1) (by decide) (by decide),packet w i (2-2) (by decide) (by decide),
    packet w i (3-1) (by decide) (by decide),packet w i (3-2) (by decide) (by decide),
    packet w i (3-3) (by decide) (by decide),h]
  simp [bits]

theorem position (w : Tape) (i r : Int) (l : 0≤r) (u : r<12) :
    mark (result w) (12*i+r) ↔ r=11 ∧ ∃ p,w i=some p ∧ p.out=true := by
  obtain ⟨d,e,f,g,b,a,h,c⟩ := strip w i
  obtain ⟨_,v,s,t,y,z,q,_⟩ := strip w (i-1)
  have n : result w (12*(i-1)+8)=false ∨ result w (12*(i-1)+10)=true := by
    rw [y,q]
    cases w (i-1) <;> simp [present]
  have m : result w (12*(i-1)+9)=false ∨ result w (12*(i-1)+10)=true := by
    rw [z,q]
    cases w (i-1) <;> simp [present]
  constructor
  · rintro ⟨r0,r5,r6,r7⟩
    by_cases j : r=11
    · subst r
      rw [c] at r0
      refine ⟨rfl,?_⟩
      cases u : w i with
      | none => rw [u] at r0;contradiction
      | some p => exact ⟨p,rfl,by rw [u] at r0;exact r0⟩
    have extra : (result w (12*i+2)=false ∧ result w (12*i+3)=true ∧
        result w (12*i+4)=true) ∨
        (result w (12*i+8)=false ∧ result w (12*i+9)=false ∧
         result w (12*i+10)=false) := by
      cases e : w i with
      | none => right;rw [b,a,h,e];decide
      | some p =>
        obtain ⟨p2,p3⟩ := border e
        left;exact ⟨p2,p3,by rw [d,e];rfl⟩
    rcases (show r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨
      r=8 ∨ r=9 ∨ r=10 by omega) with h|h|h|h|h|h|h|h|h|h|h
    · rw [show 12*i+r-7=12*(i-1)+5 by omega,v] at r7;contradiction
    · rw [show 12*i+r-7=12*(i-1)+6 by omega,s] at r7;contradiction
    · rw [show 12*i+r-7=12*(i-1)+7 by omega,t] at r7;contradiction
    · rw [show 12*i+r-7=12*(i-1)+8 by omega] at r7
      rw [show 12*i+r-5=12*(i-1)+10 by omega] at r5
      rcases n with h|h
      · rw [h] at r7;contradiction
      rw [h] at r5;contradiction
    · rw [show 12*i+r-7=12*(i-1)+9 by omega] at r7
      rw [show 12*i+r-6=12*(i-1)+10 by omega] at r6
      rcases m with h|h
      · rw [h] at r7;contradiction
      rw [h] at r6;contradiction
    · rw [h,e] at r0;contradiction
    · rw [h,f] at r0;contradiction
    · rw [h,g] at r0;contradiction
    · rw [h] at r0
      rw [show 12*i+r-5=12*i+3 by omega] at r5
      rcases extra with e|e
      · rw [e.2.1] at r5;contradiction
      rw [e.1] at r0;contradiction
    · rw [h] at r0
      rw [show 12*i+r-7=12*i+2 by omega] at r7
      rcases extra with e|e
      · rw [e.1] at r7;contradiction
      rw [e.2.1] at r0;contradiction
    · rw [h] at r0
      rw [show 12*i+r-6=12*i+4 by omega] at r6
      rcases extra with e|e
      · rw [e.2.2] at r6;contradiction
      rw [e.2.2] at r0;contradiction
  rintro ⟨rfl,p,e1,e2⟩
  rw [mark,c,show 12*i+11-5=12*i+6 by omega,show 12*i+11-6=12*i+5 by omega,
    show 12*i+11-7=12*i+4 by omega,f,e,d,e1,present,e2]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem exactMarker (w : Tape) (k : Int) :
    mark (result w) k ↔ ∃ i p,k=address i ∧ w i=some p ∧ p.out=true := by
  constructor
  · intro a
    have e := (position w (k/12) (k%12) (by omega) (by omega)).mp
      (by rw [show 12*(k/12)+k%12=k by omega];exact a)
    obtain ⟨eq,p,h,v⟩ := e
    exact ⟨k/12,p,by unfold address;omega,h,v⟩
  rintro ⟨i,p,rfl,h,v⟩
  exact (position w i 11 (by decide) (by decide)).mpr ⟨rfl,p,h,v⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate
