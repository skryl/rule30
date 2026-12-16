import Rule30.FlareForestTip

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Forest
open CTS (Program Config next halted initial)
set_option Elab.async false

variable {p : Program} {w v : Word} {t u i j : Nat} {x : Row}

theorem alone (h : run (row p w) t=run (row p v) u) :
    w=v ∧ t=u := by
  have r : tip p w t=tip p v u := by
    have a := reach p w t
    rw [h] at a
    exact a.unique (reach p v u)
  have g (d : Nat) : over p w t d=over p v u d := by rw [over,over,r,h]
  have l : w.length=v.length := by
    rcases Nat.lt_trichotomy w.length v.length with b|b|b
    · have y := (delimiter p w t (Nat.le_refl _)).mpr rfl
      rw [g,g] at y
      exact (delimiter p v u (Nat.le_of_lt b)).mp y
    · exact b
    have y := (delimiter p v u (Nat.le_refl _)).mpr rfl
    rw [←g,←g] at y
    exact ((delimiter p w t (Nat.le_of_lt b)).mp y).symm
  have e : t=u := by unfold tip at r;rw [l] at r;omega
  subst u
  refine ⟨?_,rfl⟩
  apply Classical.byContradiction
  intro f
  have y := distinguish p f t
  rw [encoded,encoded] at y
  exact y h

theorem Track.faithful {c d : Config p} (h : Track c x i) (g : Track d x j) :
    c=d ∧ i=j := by
  obtain ⟨w,_,rfl,rfl⟩ := h
  obtain ⟨v,_,rfl,e⟩ := g
  obtain ⟨rfl,b⟩ := alone e
  have a : i=j := by unfold Intercept.tickAt at b;omega
  rw [a];simp

/-- Undo one tick d sites west of a known final high. A finite
triangular inversion, used to check data retention only. -/
def undo (x : Row) (q : Int) : Nat → Bool
  | 0 => true
  | 1 => !x q
  | d+2 => localRule (x (q-↑(d+1:Nat))) (undo x q (d+1)) (undo x q d)

theorem priorBits (p : Program) (w : Word) (t d : Nat) :
    undo (run (row p w) (t+1)) (tip p w t) d=over p w t d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    match d with
    | 0 => exact (leading ..).symm
    | 1 =>
      have f := firstStep p w t
      rw [over,show tip p w (t+1)-↑(1:Nat)=tip p w t by unfold tip;omega] at f
      rw [undo,f,Bool.not_not]
    | d+2 =>
      have f := edgeStep p w t d
      rw [over,show tip p w (t+1)-↑(d+2:Nat)=tip p w t-↑(d+1:Nat) by unfold tip;omega] at f
      rw [undo,ih (d+1) (by omega),ih d (by omega),f,localRule,localRule,
        Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

def back (x : Row) (q : Int) : Row := fun a =>
  if a≤q-1 then undo x (q-1) (q-1-a).toNat else false

theorem backOne (p : Program) (w : Word) (t : Nat) :
    back (run (row p w) (t+1)) (tip p w (t+1))=run (row p w) t := by
  funext a
  rw [back,show tip p w (t+1)-1=tip p w t by unfold tip;omega]
  split
  · rw [priorBits,over,show tip p w t-↑(tip p w t-a).toNat=a by omega]
  exact ((reach p w t).2 a (by omega)).symm

def rewind (x : Row) (q : Int) : Nat → Row
  | 0 => x
  | t+1 => rewind (back x q) (q-1) t

theorem recover (p : Program) (w : Word) (t : Nat) :
    rewind (run (row p w) t) (tip p w t) t=row p w := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [rewind,backOne,show tip p w (t+1)-1=tip p w t by unfold tip;omega,ih]

theorem recoverBit (p : Program) (w : Word) (t : Nat) (h : i<w.length) :
    let q := tip p w t
    rewind (run (row p w) t) q (q-endAt p w.length).toNat (pin p w.length i)=digit w i := by
  dsimp only
  rw [show (tip p w t-endAt p w.length).toNat=t by unfold tip;omega,recover,literal p h]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Forest
