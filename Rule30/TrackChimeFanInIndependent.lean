import Rule30.TrackChimeFanInRow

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

/-! A structural independence guarantee. Each site in the
initial row depends on at most one contact. In particular no OR,
parity, population or first-position calculation is loaded into a
single site by this encoding. -/

structure Pointwise (n : Nat) (f : Word → Word) : Prop where
  fixed : ∀v : Word,v.length=n → (f v).length=(f (Z n)).length
  bit : ∀i : Nat,∃j : Nat,∀v w : Word,v.length=n → w.length=n →
    v[j]?=w[j]? → (f v)[i]?=(f w)[i]?

variable {n : Nat} {f g : Word → Word}

theorem Pointwise.same (a : Pointwise n f) (e : ∀v : Word,v.length=n → f v=g v) :
    Pointwise n g := by
  constructor
  · intro v l
    rw [←e _ l,←e _ (Z_length _),a.fixed _ l]
  intro i
  obtain ⟨j,h⟩ := a.bit i
  exact ⟨j,fun v w l t q => by rw [←e _ l,←e _ t,h _ _ l t q]⟩

theorem Pointwise.const (n : Nat) (w : Word) : Pointwise n (fun _ => w) :=
  ⟨fun _ _ => rfl,fun _ => ⟨0,fun _ _ _ _ _ => rfl⟩⟩

theorem Pointwise.append (a : Pointwise n f) (b : Pointwise n g) :
    Pointwise n (fun v => f v ++ g v) := by
  constructor
  · intro v l
    simp only [List.length_append,a.fixed _ l,b.fixed _ l]
  intro i
  by_cases t : i<(f (Z n)).length
  · obtain ⟨j,e⟩ := a.bit i
    refine ⟨j,?_⟩
    intro v w l m q
    rw [List.getElem?_append_left (by rw [a.fixed _ l];exact t),
      List.getElem?_append_left (by rw [a.fixed _ m];exact t),e _ _ l m q]
  obtain ⟨j,e⟩ := b.bit (i-(f (Z n)).length)
  refine ⟨j,?_⟩
  intro v w l m q
  rw [List.getElem?_append_right (by rw [a.fixed _ l];omega),
    List.getElem?_append_right (by rw [a.fixed _ m];omega),
    a.fixed _ l,a.fixed _ m,e _ _ l m q]

theorem Pointwise.comp (a : Pointwise n f) (b : Pointwise (f (Z n)).length g) :
    Pointwise n (fun v => g (f v)) := by
  constructor
  · intro v l
    rw [b.fixed _ (a.fixed _ l),←b.fixed (f (Z n)) rfl]
  intro i
  obtain ⟨k,t⟩ := b.bit i
  obtain ⟨j,u⟩ := a.bit k
  exact ⟨j,fun v w l m q => t _ _ (a.fixed _ l) (a.fixed _ m) (u _ _ l m q)⟩

theorem Pointwise.expand (n : Nat) (block : Bool → Word) (d : Nat)
    (e : ∀a,(block a).length=d) :
    Pointwise n (fun v => v.flatMap block) := by
  induction n with
  | zero =>
    apply (Pointwise.const 0 []).same
    intro v h
    rw [List.length_eq_zero_iff.mp h]
    rfl
  | succ n ih =>
    constructor
    · rintro (_|⟨a,v⟩) l
      · contradiction
      have h : v.length=n := by rw [List.length_cons] at l;omega
      rw [Z,List.replicate_succ,←Z,List.flatMap_cons,List.flatMap_cons,List.length_append,
        List.length_append,e,e,ih.fixed _ h]
    intro i
    by_cases t : i<d
    · refine ⟨0,?_⟩
      rintro (_|⟨a,v⟩) (_|⟨b,w⟩) l m q <;> try contradiction
      rw [List.flatMap_cons,List.flatMap_cons,
        List.getElem?_append_left (by rw [e];exact t),
        List.getElem?_append_left (by rw [e];exact t)]
      rw [show a=b from Option.some.inj q]
    obtain ⟨j,p⟩ := ih.bit (i-d)
    refine ⟨j+1,?_⟩
    rintro (_|⟨a,v⟩) (_|⟨b,w⟩) l m q <;> try contradiction
    rw [List.flatMap_cons,List.flatMap_cons,
      List.getElem?_append_right (by rw [e];omega),
      List.getElem?_append_right (by rw [e];omega),e,e]
    exact p _ _ (Nat.succ.inj l) (Nat.succ.inj m) q

theorem spread_point (n : Nat) : Pointwise n spread := by
  let cell (t : Bool) := [false,false,t,false]
  apply ((Pointwise.expand n cell 4 (fun _ => rfl)).append (Pointwise.const n [false])).same
  intro v hv
  clear hv
  induction v with
  | nil => rfl
  | cons t v ih =>
    rw [List.flatMap_cons,List.append_assoc,spread,ih]

theorem front_point (n : Nat) : Pointwise n front := by
  let tile (t : Bool) := Rally.tile (if t then .retry else .off)
  apply ((Pointwise.expand n tile 548 (fun _ => Rally.tile_size _)).append
    (Pointwise.const n Rally.cap)).same
  intro v hv
  clear hv
  induction v with
  | nil => rfl
  | cons t v ih =>
    rw [List.flatMap_cons,List.append_assoc,ih]
    rfl

end Rule30.TrackChime.FanIn
