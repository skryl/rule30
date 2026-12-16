import Rule30.TrackTripletGaps

namespace Rule30.TrackTriplet
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass.Queue
open HiddenTile.Ivy.Fifo (Word line cursor)
open ForwardLoom.Spur
open TrackClock
open Latch (table)
set_option Elab.async false

variable {P w u v : Word} {i j k d m n : Nat} {b : Bool} {H : Prop}

open ForwardLoom.Trio (lag)
open TrackChime (next)
open HiddenTile.Ivy

abbrev stream (P w : Word) := heads (table P) (Weave.input w)
abbrev rest (P w : Word) := line (table P) (Weave.input w)

def ban (a : Bits) : Nat → Bool
  | 0 => false
  | i+1 => if a i then decide (lag a i=12 ∧ i%4=2) else ban a i

theorem invariant (P w : Word) (k : Nat) : rest P w k=[] ∨
    ((k+(rest P w k).length)%4=0 ∧
     clean (lag (stream P w) k) (ban (stream P w) k) (rest P w k)) := by
  induction k with
  | zero =>
    right
    refine ⟨by change (0+(Weave.input w).length)%4=0;rw [Weave.length];omega,
      (letters w).2 6 false ?_⟩
    unfold tail
    decide
  | succ k ih =>
    unfold rest at ih ⊢
    rw [Fifo.tick,ban,lag,stream,heads]
    cases e : line (table P) (Weave.input w) k with
    | nil => exact .inl rfl
    | cons x u =>
      rw [e] at ih
      obtain ⟨p,h⟩ := ih.resolve_left (by simp)
      rw [List.length_cons] at p
      right
      cases x
      · exact ⟨by change (k+1+u.length)%4=0;omega,h⟩
      have bot := rule P (cursor (table P) k)
      rw [clean] at h
      constructor
      · change (k+1+(u++(table P).rules (cursor (table P) k)).length)%4=0
        rw [List.length_append]
        have := bot.1
        omega
      have g : flag (lag (stream P w) k) u.length =
          decide (lag (stream P w) k=12 ∧ k%4=2) := by
        have : u.length%4=1 ↔ k%4=2 := by omega
        simp [flag,this]
      rw [g] at h
      exact append h.2 bot

theorem bounds (a : stream P w k=true) :
    5≤lag (stream P w) k ∧ lag (stream P w) k≤15 ∧
    (lag (stream P w) k=6 → k%4≠3) ∧
    (ban (stream P w) k=true → lag (stream P w) k≠9) := by
  have h := invariant P w k
  change (rest P w k).headD false=true at a
  cases g : rest P w k with
  | nil => rw [g] at a;contradiction
  | cons z u =>
    rw [g] at a h
    change z=true at a
    subst z
    obtain ⟨p,c⟩ := h.resolve_left (by simp)
    rw [List.length_cons] at p
    obtain ⟨l,r,f,b⟩ := c.1
    exact ⟨l,r,by omega,b⟩

theorem track {a : Bits} (z : a i=true) (l : i<j) (sil : ∀u,i<u → u<j → a u=false) :
    lag a j+i+1=j ∧ ban a j=decide (lag a i=12 ∧ i%4=2) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [lag,ban]
    by_cases h : j=i
    · subst j;simp [z]
    obtain ⟨e,q⟩ := ih (by omega) (fun u r f=>sil u r (by omega))
    rw [sil j (by omega) (by omega)]
    exact ⟨by simp;omega,q⟩

theorem range (a : next (stream P w) i j) :
    6≤j-i ∧ j-i≤16 ∧ (j-i=7 → j%4≠3) := by
  have h := bounds a.2.2.1
  have g := (track a.1 a.2.1 a.2.2.2).1
  omega

theorem noPair (a : next (stream P w) i j) (b : next (stream P w) j k)
    (e : j-i=13) (u : j%4=2) : k-j≠10 := by
  obtain ⟨f,_⟩ := track a.1 a.2.1 a.2.2.2
  obtain ⟨v,h⟩ := track b.1 b.2.1 b.2.2.2
  have y := (bounds b.2.2.1).2.2.2
  rw [h,decide_eq_true_eq] at y
  omega

end Rule30.TrackTriplet
