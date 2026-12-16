import Rule30.TrackPostLearn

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

variable {u v : Word} (h : u≠[]) {a i j k d e : Nat} {b c : Bool}

theorem Ready.unique (x : Ready u a i d b) (y : Ready u a j e c) :
    i=j ∧ d=e ∧ b=c := by
  obtain ⟨p,f,s,v,g⟩ := x
  obtain ⟨q,t,r,w,z⟩ := y
  have y := First.unique p.2.2.1 q.2.2.1;subst j
  have y := f.unique t;subst e
  have y := v.unique w;subst r
  exact ⟨rfl,rfl,g.symm.trans z⟩

theorem Ready.live (x : Ready u a i d b) : ¬End u a := by
  rintro ⟨j,v,l⟩
  rw [First.unique v x.1.2.2.1] at l
  exact l x.1.2.2.2

include h in
theorem issued (j : Nat) (b : Bool) (v : Word) :
    Ready u (launch (j+1) (b::v)) (lag j) (lag (j+1)) b := by
  have y := TrackNext.delta (j+1) b v
  have z := Nat.two_pow_pos (j+1)
  have w := (Queue.range (j+1) (b::v)).1
  have f := TrackNative.eligible (j:=1) w
  rw [Nat.pow_one,Nat.dvd_iff_mod_eq_zero,rank (indexed ..)] at f
  refine ⟨⟨w,f.mpr (by omega),label h w (rank (indexed ..)),
    (used h ..).mpr (by omega)⟩,following h (by rw [Nat.pow_succ];omega),
    _,learn h j,?_⟩
  rw [atLag h,atLag h,decode]

include h in
theorem ended (j : Nat) :
    End u (launch (j+1) v) ↔ v=[] := by
  cases v with
  | cons b v => exact iff_of_false (issued h j b v).live (by simp)
  | nil =>
    rw [Queue.vacant]
    exact iff_of_true ⟨_,label h (Nat.two_pow_pos _) (levelAt _),
      fun z => Nat.lt_irrefl _ ((used h ..).mp z)⟩ rfl

end Rule30.TrackPost
