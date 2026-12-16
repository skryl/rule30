import Rule30.CopperRondoPairs

/-! Once either test fires it recurs exactly every fourth high pulse. The phase can be acquired from any honest high-only suffix. -/
namespace Rule30.Copper.Rondo
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding gap
open HiddenTile.Ivy.Fifo (Word cursor line)
open Track (High)
open Track.Latch (machine Emitter initial seed table)
open Track.Latch.Clock (trace)
open Track.Latch.Bell (Tuned tick weight Adj valid Honest dates)
open TrackClock (gap starts strobes)
open ForwardLoom.Spur (heads)
set_option Elab.async false
set_option maxRecDepth 6200

variable {P v : Word} {H : Prop} {i j k : Nat}

variable {r : Nat → Nat} {m : Nat} {b : Bool}

theorem sound (h : Emitter P v H) (s : Slot P v b i) : H :=
  Minuet.half_sound h ⟨b,s⟩

theorem after (s : Slot P v b i) :
    Slot P v (!b) (i+20) := by
  unfold Slot at *
  rw [Code.plus,s,Track.Latch.half]

theorem next_tag (e : Honest P v r) (s : Slot P v b (r m)) :
    r (m+2)=r m+20 ∧ Slot P v (!b) (r (m+2)) := by
  have w := (spacing s (e m) (e (m+1))).2
  exact ⟨w,by rw [show r (m+2)=r m+20 from w];exact after s⟩

theorem each (e : Honest P v r) (s : Slot P v b (r m)) (a : Nat) :
    r (m+4*a)=r m+40*a ∧ Slot P v b (r (m+4*a)) := by
  induction a with
  | zero => exact ⟨rfl,s⟩
  | succ a ih =>
    obtain ⟨x,y⟩ := next_tag e ih.2
    obtain ⟨z,w⟩ := next_tag e y
    rw [Bool.not_not] at w
    rw [Nat.mul_succ,Nat.mul_succ,show m+(4*a+4)=m+4*a+2+2 by omega]
    rw [x,ih.1] at z
    exact ⟨z.trans (by omega),w⟩

theorem cadence (t : Tuned P) (h : Emitter P v H) (e : Honest P v r)
    (s : Slot P v b (r m)) (l : Nat) :
    pulse b (dates P v b r) (m+l) ↔ l%4=0 := by
  rw [match_pair t h e]
  obtain ⟨_,w⟩ := each e s (l/4)
  have p := align h w
  have ⟨y,v⟩ := next_tag e w
  have x := align h v
  have u := (spacing w (e _) (e _)).1
  have z := (spacing v (e _) (e _)).1
  constructor
  · intro a
    have d := align h a
    have m1 : (m+l=m+4*(l/4)+1) ∨ (m+l=m+4*(l/4)+2) ∨
        (m+l=m+4*(l/4)+2+1) ∨ l%4=0 := by omega
    rcases m1 with g|g|g|g
    · rw [g,u] at d
      cases b <;> simp [turn,Weave.slot] at p d <;> omega
    · rw [g] at d
      cases b <;> simp [Weave.slot] at d x <;> omega
    · rw [g,z] at d
      cases b <;> simp [turn,Weave.slot] at d x <;> omega
    exact g
  intro u
  rw [show l=4*(l/4) by omega]
  exact w

theorem recover (t : Tuned P) (h : Emitter P v H) (e : Honest P v r) (b : Bool)
    (n : Nat) :
    (∃m,n≤m ∧ ∀l,pulse b (dates P v b r) (m+l) ↔ l%4=0) ↔ H := by
  constructor
  · rintro ⟨m,_,z⟩
    exact sound h ((match_pair t h e b _).mp ((z 0).mpr rfl))
  intro u
  obtain ⟨j,w⟩ := h.stable u
  let y := j+40*(r 0)
  let i := y+(if b then 20 else 0)
  have s : Slot P v b i := by
    rw [Slot,show i=j+40*r 0+(if b then 20 else 0) from rfl,Code.plus,(w _).1]
    exact shift P b
  obtain ⟨m,g⟩ := e.cover i (by unfold i y;omega) ((heads_at s 0 (by decide)).mpr (Or.inl rfl))
  have d : Slot P v b (r m) := by rw [g];exact s
  exact ⟨m+4*n,by omega,cadence t h e (each e d n).2⟩

end Rule30.Copper.Rondo
