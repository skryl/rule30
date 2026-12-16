import Rule30.DoubleRelayBobbinTrackLatchEdgeReturn

/-! One missing high at the start of a live frame gives precisely
the terminal pair on both installations. Arbitrary deletions can
imitate every infinite sequence of arrival phases. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Edge.Window
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable {p v : Word} {H : Prop} {lit : Bool} {f : Nat → Prop} {d n : Nat}

theorem lower (h : Emitter p v H) (lit : Bool) (d k : Nat) :
    k≤Duo.arrival p v lit d k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have r : Duo.arrival p v lit d k<Duo.arrival p v lit d (k+1) := by
      unfold Duo.arrival
      apply Nat.add_lt_add_left
      cases lit
      · exact TrackClock.increases _ _ _
      exact TrackOrigin.rises (Duo.live h) _
    exact Nat.lt_of_le_of_lt ih r

def without (f : Nat → Prop) (t : Nat) := fun i => f i ∧ i≠t

theorem skip {a b c : Nat} (u : TrackChime.adjacent f a b) (w : TrackChime.adjacent f b c) :
    TrackChime.adjacent (without f b) a c := by
  refine ⟨⟨u.1,Nat.ne_of_lt u.2.1⟩,Nat.lt_trans u.2.1 w.2.1,
    ⟨w.2.2.1,Ne.symm (Nat.ne_of_lt w.2.1)⟩,?_⟩
  rintro t l r ⟨y,g⟩
  rcases Nat.lt_trichotomy t b with e|e|e
  · exact u.2.2.2 t l e y
  · exact g e
  exact w.2.2.2 t e r y

theorem Run.lost {r : Nat → Nat} (e : Run f lit d n r) (h : 3≤n) :
    TrackChime.adjacent f (r 0) (r 1) ∧ TrackChime.adjacent f (r 1) (r 2) ∧
    TrackChime.adjacent (without f (r 1)) (r 0) (r 2) ∧
    r 0%7=(d+Duo.left lit)%7 ∧ r 2%7=(d+Duo.right lit)%7 := by
  have a := e.2 0 (by omega)
  have b := e.2 1 (by omega)
  refine ⟨a,b,skip a b,?_,?_⟩
  · simpa using (e.1 0 (by omega)).2
  rw [(e.1 2 (by omega)).2]
  cases lit <;> simp only [Duo.left,Duo.right,stride,Bool.false_eq_true,if_true,if_false] <;> omega

def Full (f : Nat → Prop) := ∀b (z : Fin 7),∃t,b≤t ∧ f t ∧ t%7=z.val

theorem Full.write (h : Full f) (z : Nat → Fin 7) (pace : Nat → Nat) :
    ∃r : Nat → Nat,(∀i,r i<r (i+1)) ∧ ∀i,pace i≤r i ∧ f (r i) ∧ r i%7=(z i).val := by
  let choose (b i : Nat) := Classical.choose (h b (z i))
  have y (b i : Nat) : b≤choose b i ∧ f (choose b i) ∧ choose b i%7=(z i).val :=
    Classical.choose_spec (h b (z i))
  let r (i : Nat) := Nat.rec (motive:=fun _ => Nat) (choose (pace 0) 0)
    (fun n t => choose (max (t+1) (pace (n+1))) (n+1)) i
  have e (i : Nat) : r (i+1)=choose (max (r i+1) (pace (i+1))) (i+1) := rfl
  refine ⟨r,fun i => ?_,?_⟩
  · rw [e]
    exact Nat.le_trans (Nat.le_max_left _ _) (y _ _).1
  rintro (_|i)
  · exact y _ _
  rw [e]
  exact ⟨Nat.le_trans (Nat.le_max_right _ _) (y _ _).1,(y _ _).2⟩

end Rule30.DoubleRelay.Bobbin.Track.Latch.Edge.Window

namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Edge.Script
open Window (Run Full without)
set_option Elab.async false

variable {n : Nat} (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))
    (no : ¬Halts (Two.step q) (Two.stopped q) s)

include no

theorem erase (lit : Bool) (d bound : Nat) :
    let f := Duo.pulses P (word q s) lit d
    ¬Duo.pair lit f ∧ ∃a b c,bound≤a ∧ TrackChime.adjacent f a b ∧
      TrackChime.adjacent f b c ∧ TrackChime.adjacent (without f b) a c ∧
      a%7=(d+Duo.left lit)%7 ∧ c%7=(d+Duo.right lit)%7 := by
  obtain ⟨k,g,r⟩ := late_window q s no lit d bound
  refine ⟨fun y => no ((pair q s lit d).mp y),_,_,_,?_,r.lost (by decide)⟩
  exact Nat.le_trans (by omega) (Window.lower (correct q s) lit d _)

theorem false_pair (lit : Bool) (d bound : Nat) :
    let f := Duo.pulses P (word q s) lit d
    ∃t,bound≤t ∧ f t ∧ Duo.hits lit d (without f t) ∧ Duo.pair lit (without f t) := by
  obtain ⟨a,b,c,l,r,_,p,h,u⟩ := (erase q s no lit d bound).2
  have y : Duo.hits lit d (without (Duo.pulses P (word q s) lit d) b) := ⟨a,c,p,h,u⟩
  exact ⟨b,Nat.le_trans l (Nat.le_of_lt r.2.1),r.2.2.1,y,Duo.simple y⟩

theorem all_phases (lit : Bool) (d : Nat) : Full (Duo.pulses P (word q s) lit d) := by
  intro b z
  obtain ⟨k,g,r⟩ := late_window q s no lit d b
  obtain ⟨j,_,_,u,l⟩ := r.cover 0 z (by decide)
  exact ⟨_,Nat.le_trans (by omega) (Window.lower (correct q s) lit d (k+16+24*j)),u,l⟩

theorem imitate (lit : Bool) (d : Nat) (z : Nat → Fin 7) (pace : Nat → Nat) :
    ∃r : Nat → Nat,(∀i,r i<r (i+1)) ∧ ∀i,pace i≤r i ∧
      Duo.pulses P (word q s) lit d (r i) ∧ r i%7=(z i).val :=
  (all_phases q s no lit d).write z pace

end Rule30.DoubleRelay.Bobbin.Track.Latch.Edge.Script
