import Rule30.DrumPitchLogicSelector

/-! A slot with an unrestricted sequence of selectors. Every fifth block
gives one report sample and one data sample at the same moving site. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Selector
open DrumMirror.Rail (Held)
open Penta
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

variable {x : Row} {ys : List Nat} {u : Data} {f : Update} {a : Bool}
    {q : Nat → Query} {j n : Nat}

def Ready (x : Row) (ys : List Nat) (a : Bool) (q : Nat → Query) (n : Nat)
    (f : Update) (u : Data) := Door x (body a q n f++ys) u

theorem enter (h : Held x (slot a q n f++ys) 20 (entry u)) :
    Ready (film x) ys a q n f u := by
  rw [slot,List.append_assoc,(gates u).1] at h
  exact (openGate (u:=u) h).1

theorem first (h : Ready x ys a q n f u) :
    Held (stepBy (release x) 9) (codes (train q 2 n)++(codes (finish f)++ys)) 20
        (word (stage u)) ∧
    pair x 0 (report a u) false ∧ pair x 1 false false := by
  have b := Door.release h
  simp only [body,List.append_assoc,← (packet u).2] at b
  obtain ⟨c,d⟩ := execute b (leadOK a u).1
  obtain ⟨e,g⟩ := execute c (leadOK a u).2
  have l : (lead a).length=4 := by cases a <;> rfl
  have m : (settle a).length=5 := by cases a <;> rfl
  rw [l,m,← stepBy_add] at e
  rw [l] at d
  rw [l,m] at g
  have d₁ := (d 1 (by decide)).2 rfl
  have d₂ := (d 3 (by decide)).2 rfl
  have g₁ := (g 2 (by decide)).2 rfl
  have g₂ := (g 4 (by decide)).2 rfl
  rw [← atLamp,← place,aligned] at d₁ d₂
  rw [← atLamp,← place,← stepBy_add,aligned] at g₁ g₂
  refine ⟨e,?_,?_⟩
  · rw [pair,← atLamp,← atLamp]
    cases z : report a u <;> rw [z] at d₁ d₂ <;> exact ⟨d₁,d₂⟩
  rw [pair,← atLamp,← atLamp]
  exact ⟨g₁,g₂⟩

theorem moved (k i : Nat) (b c : Bool)
    (h : pair (film (stepBy (release x) k)) i b c)
    (e : 1+k+5*i=5*j) : pair x j b c := by
  rw [aligned,pair,← atLamp,← atLamp,← compose,← compose,
    show 1+k+(5*i+2)=5*j+2 by omega,show 1+k+(5*i+4)=5*j+4 by omega] at h
  rw [pair,← atLamp,← atLamp]
  exact h

def sampleAt (q : Nat → Query) (n k : Nat) :=
  if 2≤k ∧ k<n+2 then q k else none

theorem runSlot (h : Ready x ys a q n f u) :
    Held (stepBy (release x) (5*(n+6)-1)) ys 20 (entry (f u)) ∧
    ∀k,k<n+6 → pair x k (decide (k=0) && report a u) (test u (sampleAt q n k)) := by
  obtain ⟨b,c,d⟩ := first h
  obtain ⟨e,g⟩ := through b
  obtain ⟨r,s⟩ := ending e
  rw [← stepBy_add,← stepBy_add,show 9+(5*n+20)=5*(n+6)-1 by omega] at r
  refine ⟨r,?_⟩
  intro k l
  have low : test u none=false := by simp [test]
  by_cases z : k=0
  · subst k
    rw [sampleAt,if_neg (by omega),low]
    exact c
  rw [decide_eq_false z,Bool.false_and]
  by_cases one : k=1
  · subst k
    rw [sampleAt,if_neg (by omega),low]
    exact d
  by_cases early : k<n+2
  · have v := g (k-2) (by omega)
    rw [show 2+(k-2)=k by omega] at v
    rw [sampleAt,if_pos (by omega)]
    exact moved _ _ _ _ v (by omega)
  have v := s (k-(n+2)) (by omega)
  rw [← stepBy_add] at v
  rw [sampleAt,if_neg (by omega),low]
  exact moved _ _ _ _ v (by omega)

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Selector
