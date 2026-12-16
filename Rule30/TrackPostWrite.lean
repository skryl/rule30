import Rule30.TrackPostLimit

namespace Rule30.TrackPost
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State input origin
open TrackCable (Message Wire)
open TrackNative (Impact Corridor hit delay rank)
open TrackStripe (input origin edge depth growing scan EndAt Known learned raw)
open TrackSeed (boundAge levelAt)
open TrackNext (site ray decode)
open TrackCable (Count)

def Line (u : Word) (a d t : Nat) :=
  t%2=a%2 ∧ ∀r, r≤d → trace u t r=trace u a r

def Append (u : Word) (c : Nat) (w : Word) (a : Nat) :=
  ∃d,Tall u c d ∧ Count (Line u c d) c (body w) a

variable {u : Word} (h : u≠[]) {c a s j : Nat}

include h in
theorem again (l : c≤s) (e : 2^(j+2)∣s-c) :
    First (Line u c (lag j)) (s+1) (s+2^(j+2)) := by
  have z := Nat.two_pow_pos (j+2)
  refine ⟨by omega,(matchIff h (by omega)).mpr ?_,?_⟩
  · rw [show s+2^(j+2)-c=s-c+2^(j+2) by omega]
    exact Nat.dvd_add e (Nat.dvd_refl _)
  intro i y p t
  have f := Nat.dvd_sub ((matchIff h (show c<i by omega)).mp t) e
  have := Nat.le_of_dvd (show 0<i-c-(s-c) by omega) f;omega

include h in
theorem times (c j n : Nat) :
    Count (Line u c (lag j)) c n (c+2^(j+2)*n) := by
  induction n with
  | zero => simpa using (Count.zero (L:=Line u c (lag j)) (a:=c))
  | succ n ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact .next ih (again h (Nat.le_add_right _ _) (by
      rw [Nat.add_sub_cancel_left];exact Nat.dvd_mul_right ..))

include h in
theorem write (j : Nat) (v w : Word) :
    Append u (launch (j+3) v) w a ↔ a=launch (j+3) (v++w) := by
  have p := bound h j v
  have z := times h (launch (j+3) v) (limit (j+3) v-2) (body w)
  rw [show limit (j+3) v-2+2=limit (j+3) v by unfold Queue.limit;omega] at z
  rw [Queue.added,Nat.add_comm (2^(limit (j+3) v)*body w)]
  constructor
  · rintro ⟨d,f,g⟩
    rw [f.unique p] at g;exact g.unique z
  rintro rfl
  exact ⟨_,p,z⟩

end Rule30.TrackPost
