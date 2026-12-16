import Rule30.TrackChimeFanInSentinel

namespace Rule30.TrackChime.FanIn
open Rule30.DoubleRelay.Bobbin.Track hiding frame
open Rule30.DoubleRelay.Bobbin
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.Quick.Seven.Library
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
set_option maxRecDepth 6000
open Weave (Machine State)
open Rally (U bank S Room encode output sel train spread retries)

/-! The alphabet is unconstrained. Every Boolean vector of
the chosen length is accepted by one common layout. -/

def front (v : Word) := Rally.strip (retries v)
def marks (v : Word) := sel (front v)
def command (m r : Nat) (v : Word) := suffix (S m) (S r) v (marks v)
def input (m r : Nat) (v : Word) := front v ++ spread (command m r v)
def first (m r : Nat) (v : Word) := raw (S m) (S r) v (marks v)
def core (m r : Nat) (v : Word) := pick (S m) 0 (first m r v)

structure Size (n m r : Nat) : Prop where
  large : 548*n+561≤S m
  enough : 3*n<S r

variable (m r : Nat) (v : Word)

theorem front_length : (front v).length=548*v.length+560 := by
  rw [front,Rally.length,retries,List.length_map]

theorem aligned : (front v).length%4=0 := Rally.aligned_strip _

theorem marks_length : (marks v).length=137*v.length+140 := by
  rw [marks,sel,pick_length,front_length];omega

theorem fit (h : Size v.length m r) : Fits (S m) (S r) v (marks v) := by
  have t := h.large
  refine ⟨by omega,?_,?_,h.enough⟩
  · cases m with
    | zero => have : S 0=1 := rfl;omega
    | succ m => rw [Rally.factor];omega
  rw [output,List.length_cons]
  have := (Rally.size (marks v)).2.1
  rw [marks_length] at this
  omega

theorem extent : (input m r v).length=4*(marks v ++ command m r v).length+1 := by
  rw [input,List.length_append,front_length,Rally.spread_size,List.length_append,
    marks_length];omega

theorem selection : sel (input m r v)=marks v ++ command m r v := by
  rw [input,Rally.sel_append _ _ (aligned v),Rally.spread_sel];rfl

theorem result_size (h : Size v.length m r) :
    (first m r v).length=S m*span (S r) v := (fit m r v h).size

theorem header_mod (h : Size v.length m r) :
    (marks v ++ command m r v).length%3=1 := by
  have w : (output (marks v ++ command m r v)).length=S m*span (S r) v :=
    result_size m r v h
  have t := congrArg (·%3) w
  dsimp only at t
  rw [output,List.length_cons,Nat.mul_mod,Rally.residue,Nat.one_mul,span] at t
  have := Rally.residue r
  have := Rally.size (marks v ++ command m r v)
  omega

theorem pad (h : Size v.length m r) : TrackUniform.pad (input m r v)=5 := by
  rw [TrackUniform.pad,extent]
  have := header_mod m r v h
  omega

theorem sweep :
    (Latch.machine U).state (false,input m r v) 2=(false,first m r v) := by
  rw [Rally.selected _ (by rw [extent];omega),selection];rfl

theorem compact (h : Size v.length m r) :
    (Latch.machine U).state (false,input m r v) (2+2*m)=(false,core m r v) := by
  rw [Machine.advance,sweep]
  exact (Latch.Silence.selected_at U _ _ _ (result_size m r v h)).1

theorem sentinel (h : Size v.length m r) :
    Spike (core m r v) (span (S r) v) (target (S r) v) :=
  (fit m r v h).sentinel

theorem wide (h : Size v.length m r) : 2^(2+2*m)<(input m r v).length := by
  have g : (output (marks v ++ command m r v)).length=S m*span (S r) v :=
    result_size m r v h
  rw [output,List.length_cons] at g
  have t : 5≤span (S r) v := by unfold span;have := h.enough;omega
  have u := Nat.mul_le_mul_left (S m) t
  have := (Rally.size (marks v ++ command m r v)).2.1
  have := h.large
  rw [extent,Nat.pow_add,←show S m=2^(2*m) by rfl];omega

theorem exact_input (h : Size v.length m r) : Terminal (input m r v) ↔ 0<3*pop v := by
  have e := check (core m r v) r (3*pop v) (sentinel m r v h)
    (by have := population v;have := h.enough;omega)
  rw [←e]
  constructor
  · rintro ⟨i,t⟩
    have d : 2+2*m≤i := by
      have b := Latch.wide U (false,input m r v) i
      rw [t,Nat.mul_one] at b
      change (input m r v).length≤2^i at b
      apply Nat.le_of_not_lt
      intro f
      have := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_lt f)
      have := wide m r v h
      omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le d
    rw [Machine.advance,compact m r v h] at t
    exact ⟨_,t⟩
  rintro ⟨j,t⟩
  refine ⟨2+2*m+j,?_⟩
  rw [Machine.advance,compact m r v h];exact t

theorem source (h : Size v.length m r) :
    Latch.Emitter U (input m r v) (Rally.signal (retries v)=true) := by
  apply Latch.Edge.of_unit
  · intro z
    have := extent m r v
    rw [z,List.length_nil] at this
    omega
  exact (exact_input m r v h).trans (any v).symm

end Rule30.TrackChime.FanIn
