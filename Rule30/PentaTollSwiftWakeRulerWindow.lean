import Rule30.PentaTollSwiftWakeRulerGlide

/-!
The four taps at a stop read a fixed two-row pattern. The packet
calculation here rules out every unintended match, including gaps
and the blank part beyond the final packet.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate
set_option Elab.async false
set_option maxHeartbeats 1700000

def window (w : Tape) (k : Int) :=
  result w k=true ∧ result w (k-6)=false ∧
    slot (seed w) 1 (k-7)=false ∧ slot (seed w) 1 (k-9)=true

variable {w : Tape} {i : Int} {p : Inputs}

theorem firstBorder (h : w i=some p) :
    slot (seed w) 1 (12*i+1)=true ∧ slot (seed w) 1 (12*i+2)=true := by
  simp only [first,Int.add_sub_assoc,packet w i 1 (by decide) (by decide),
    packet w i 2 (by decide) (by decide),packet w i (1-1) (by decide) (by decide),
    packet w i (2-1) (by decide) (by decide),packet w i (2-2) (by decide) (by decide),h]
  simp [bits]

theorem firstGap (w : Tape) (i r : Int) (l : 3≤r) (u : r<8) :
    slot (seed w) 1 (12*i+r)=false := by
  rw [first,Int.add_sub_assoc,Int.add_sub_assoc,packet _ _ r (by omega) (by omega),
    packet _ _ (r-1) (by omega) (by omega),packet _ _ (r-2) (by omega) (by omega)]
  have g (a : Int) (v : 1≤a) (b : a<8) : bits (w i) a=false := by
    cases w i with
    | none => rfl
    | some p =>
      rw [bits,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  rw [g r (by omega) u,g _ (by omega) (by omega),g _ (by omega) (by omega)]
  rfl

theorem atPosition (w : Tape) (i r : Int) (l : 0≤r) (u : r<12) :
    window w (12*i+r) ↔ r=11 ∧ ∃ p,w i=some p ∧ p.out=true := by
  obtain ⟨d,e,f,g,b,a,h,c⟩ := strip w i
  constructor
  · rintro ⟨z,z6,y7,y9⟩
    have m : 5≤r := by
      apply Int.le_of_not_gt
      intro n
      rw [show 12*i+r-9=12*(i-1)+(r+3) by omega,firstGap _ _ _ (by omega) (by omega)] at y9
      contradiction
    have n : 8≤r := by
      by_cases v : 8≤r
      · exact v
      rcases (show r=5 ∨ r=6 ∨ r=7 by omega) with rfl|rfl|rfl
      · rw [e] at z;contradiction
      · rw [f] at z;contradiction
      rw [g] at z;contradiction
    cases q : w i with
    | none =>
      rw [q] at b a h c
      rcases (show r=8 ∨ r=9 ∨ r=10 ∨ r=11 by omega) with rfl|rfl|rfl|rfl
      · rw [b] at z;contradiction
      · rw [a] at z;contradiction
      · rw [h] at z;contradiction
      rw [c] at z;contradiction
    | some p =>
      obtain ⟨l1,l2⟩ := firstBorder q
      rcases (show r=8 ∨ r=9 ∨ r=10 ∨ r=11 by omega) with rfl|rfl|rfl|rfl
      · rw [show 12*i+8-7=12*i+1 by omega,l1] at y7;contradiction
      · rw [show 12*i+9-7=12*i+2 by omega,l2] at y7;contradiction
      · rw [show 12*i+10-6=12*i+4 by omega,d,q] at z6;contradiction
      rw [c,q] at z
      exact ⟨rfl,p,rfl,z⟩
  rintro ⟨rfl,p,q,v⟩
  rw [window,c,q,present,v,show 12*i+11-6=12*i+5 by omega,
    show 12*i+11-7=12*i+4 by omega,show 12*i+11-9=12*i+2 by omega,e,
    firstGap _ _ _ (by decide) (by decide),(firstBorder q).2]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem equivalent (w : Tape) (k : Int) :
    window w k ↔ mark (result w) k := by
  have e := (atPosition w (k/12) (k%12) (by omega) (by omega)).trans
    (position w _ _ (by omega) (by omega)).symm
  rw [show 12*(k/12)+k%12=k by omega] at e
  exact e

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate
