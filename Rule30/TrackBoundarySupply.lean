import Rule30.TrackBoundaryExample

namespace Rule30.TrackBoundary
open Ruler (frame)
open Rotor.Front.Pair.Compass.Queue
open TrackChime.Cycle (delta search bound returns)
open ForwardLoom.B75
set_option Elab.async false
variable {x y : Row} {R p n t i j k : Nat} {d a : Int}

open DoubleRelay.Bobbin.Track.Latch (Emitter)
open TrackTriplet (stream rest)
open HiddenTile.Ivy
open HiddenTile.Ivy.Fifo (Word)
open TrackEcho (covers supplies copies route)
open Diagonal (stutter)
open TagRelay.Apex.Beacon.Long (test count)
variable {P w : Word} {H : Prop} {keep : Nat → TrackLanding.Slot → Prop}

theorem high (h : Emitter P w H) (k : Nat) : ∃j≥k,stream P w j=true := by
  suffices ∀n i,(rest P w i).length≤n → ∃j≥i,stream P w j=true from this _ k (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro i a
    exact False.elim (h.ongoing i (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero a)))
  | succ n ih =>
    intro i a
    cases e : rest P w i with
    | nil => exact False.elim (h.ongoing i e)
    | cons b v =>
      cases b
      · have z : rest P w (i+1)=v := by
          unfold rest at *
          rw [Fifo.tick,e]
          rfl
        rw [e,List.length_cons] at a
        obtain ⟨j,l,u⟩ := ih (i+1) (by rw [z];omega)
        exact ⟨j,by omega,u⟩
      · refine ⟨i,Nat.le_refl _,?_⟩
        change (rest P w i).headD false=true
        rw [e]
        rfl

theorem even (h : Emitter P w H) (v : route P w keep i n) : n%2=0 := by
  obtain ⟨s,_,_,f⟩ := v
  have e := TrackLanding.grid h i s
  unfold Diagonal.date at f
  omega

theorem working (h : Emitter P w H) (l : covers P w keep)
    (g : Diagonal.Armed stutter x 0) (e : supplies P w keep x) (b : ¬H) (n : Nat) :
    Diagonal.enable x n=true := by
  rw [(Diagonal.line g n).2]
  apply decide_eq_true
  intro q
  apply b
  apply (TrackEcho.conditional h l g e false).1.mp
  exact ⟨_,(Diagonal.sensor g false _).mpr ⟨n,rfl,q⟩⟩

theorem growing (h : Emitter P w H) (i : Nat) (s : TrackLanding.Slot) :
    i≤TrackLanding.target P w i s := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    exact Nat.le_trans (Nat.succ_le_succ ih) (TrackLanding.ordered h (Nat.lt_succ_self i) s s)

/-- On a correctly supplied receiver, a live computation produces
arbitrarily late violations of the 35-slot period even after losses. -/
theorem active (h : Emitter P w H) (l : covers P w keep)
    (g : Diagonal.Armed stutter x 0) (e : supplies P w keep x) (b : ¬H) :
    Dynamic x Diagonal.round := by
  apply irregular
  intro m
  obtain ⟨i,i0,v⟩ := high h (1048576*m)
  obtain ⟨s,u⟩ := l i v
  let n := TrackLanding.target P w i s/1048576
  have a : route P w keep i n := by
    refine ⟨s,u,(TrackEcho.signal h i s).trans v,?_⟩
    have := TrackLanding.grid h i s
    unfold Diagonal.date n
    omega
  have f (k : Nat) := e k (working h l g e b k)
  have j := (f n).mpr ⟨i,a⟩
  have r := growing h i s
  refine ⟨n,by unfold n;omega,?_⟩
  intro q
  obtain ⟨i',z⟩ := (f (n+35)).mp (q.trans j)
  have := even h z
  have := even h a
  omega

/-- Test an installation without deciding whether the program halts.
A missing moving clock rank requires a bounded, genuine physical hit. -/
theorem necessary (h : Emitter P w H) (l : covers P w keep)
    (g : Diagonal.Armed stutter x 0) (e : supplies P w keep x)
    (hp : 0<p) (u : ∀i≥d,frame x p i=x i) (dense : Bool)
    (q : frame x p (tap x d p Diagonal.round)=x (tap x d p Diagonal.round)) :
    H ∧ ∃s,s<2*p+Diagonal.round ∧ test count dense x s := by
  have w0 := receiver g
  have z := (exact w0 u).mp q
  have b : H := Classical.byContradiction fun a => noPeriod w0 (active h l g e a) hp z
  obtain ⟨_,v⟩ := (TrackEcho.conditional h l g e dense).1.mpr b
  exact ⟨b,earlier w0 hp z v⟩

theorem incompatible (h : Emitter P w H) (l : covers P w keep)
    (g : Diagonal.Armed stutter x 0)
    (hp : 0<p) (u : ∀i≥d,frame x p i=x i) (dense : Bool)
    (q : frame x p (tap x d p Diagonal.round)=x (tap x d p Diagonal.round))
    (quiet : ∀s,s<2*p+Diagonal.round → ¬test count dense x s) :
    ¬ supplies P w keep x := by
  intro e
  obtain ⟨_,s,a,b⟩ := necessary h l g e hp u dense q
  exact quiet s a b

end Rule30.TrackBoundary
