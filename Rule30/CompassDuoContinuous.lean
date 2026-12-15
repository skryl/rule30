import Rule30.CompassDuoTrace

/-!
Realize a complete command as a tick-indexed path of three
walkers. Testing the instantaneous flash throughout the command
agrees with the report used by the halting equivalence. This
holds for arbitrary pair readings during the write interval.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Duo

open Axle (Tracks State Command)
open Queue (data)
open ForwardRhythm (Read Hit width)
open ForwardLocal (now)
open ForwardSlice (device)
open ForwardWitness (bits)
open CTS (Program Config)

variable {p : Program} {c : Config p} {O d n : Nat} {s u : State} {e : Hit} {m : Bool}

def seen (d : Nat) (g : Nat → Bank) (pair : Nat → Bool × Bool) (r : Nat) :=
  ∃ i, 0<i ∧ i≤r ∧ flash d (g i) (pair i)

theorem readDisplay (h : Read d s.pair s.clock e) (v : s.clock=width d n) (m : Bool) :
    Display d (entry m s.clock) (length d s.pair e) (entry (atEnd e) e.clock)
      (front d m s.pair s.clock e) := by
  rw [v] at h ⊢
  constructor
  · rw [start]; exact .refl _
  · rw [←final h m]
    rw [reset]
    split
    · exact .swap _
    exact .refl _
  intro i _
  exact ⟨_,_,.refl _,legal d m s.pair e i,by rw [step h];exact .refl _⟩

theorem display (f : Read d s.pair s.clock e) (v : s.clock=width d n)
    (h : Connect d m s u e) :
    let T := now d u.pair-now d s.pair
    let L := length d s.pair e
    L≤T ∧ ∃ g, Display d (entry m s.clock) T (entry (atEnd e) u.clock) g ∧
      (∀ t, t≤L → g t=front d m s.pair s.clock e t) ∧
      (∀ t, L<t → t≤T → ¬twice d (g t)) := by
  have q := readDisplay f v m
  have r : reset e (front d m s.pair s.clock e (length d s.pair e))=entry (atEnd e) e.clock := by
    rw [v] at f ⊢
    exact final f m
  have i := ForwardWitness.elapsed f
  change now d s.pair+length d s.pair e=now d (e.out d) at i
  unfold Connect at h
  dsimp only at h ⊢
  rw [r] at h
  rcases h with ⟨j,k⟩|⟨j,k⟩
  · rw [←j,Nat.add_sub_cancel_left,←k]
    exact ⟨Nat.le_refl _,_,q,fun _ _ => rfl,by intros;omega⟩
  obtain ⟨g,w,y⟩ := k.display
  have l := q.joined w
  rw [show length d s.pair e+(now d u.pair-(now d s.pair+length d s.pair e))=
      now d u.pair-now d s.pair by omega] at l
  refine ⟨by omega,_,l,?_,?_⟩
  · intro t b;rw [join,if_pos b]
  intro t b a
  rw [join,if_neg (by omega)]
  exact y _ (by omega)

theorem continuous (a : Tracks O s c) (f : Read (data p).length s.pair s.clock e)
    (j : Command (data p).length (device p) s u) (m : Bool) :
    let d := (data p).length
    let T := now d u.pair-now d s.pair
    ∃ g, Display d (entry m s.clock) T (entry (atEnd e) u.clock) g ∧
      ∀ pair, (∀ t, t≤length d s.pair e → pair t=bits s.pair e t) →
        (seen d g pair T ↔ Event d m s) := by
  have m₀ := connect a f j m
  obtain ⟨_,_,_,_,_,h⟩ := a
  obtain ⟨r,g,q,v,k⟩ := display f h.clock m₀
  refine ⟨_,q,?_⟩
  intro pair p'
  constructor
  · rintro ⟨t,i,l,y⟩
    have b : t≤length (data p).length s.pair e := by
      by_cases z : length (data p).length s.pair e<t
      · exact False.elim (k t z l y.1)
      omega
    rw [p' _ b,v _ b] at y
    exact ⟨e,t,f,i,b,y⟩
  rintro ⟨_,t,i,l,y,z⟩
  obtain rfl := f.unique i
  exact ⟨t,l,Nat.le_trans y r,by rw [p' _ y,v _ y];exact z⟩

end Rule30.Rotor.Front.Pair.Compass.Duo
