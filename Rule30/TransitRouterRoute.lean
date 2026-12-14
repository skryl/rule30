import Rule30.TransitRouterNetwork

/-!
Every sufficiently late terminal gate is the end of a complete chain
of successive physical transfers. A gate in the middle receives an
input from the preceding pulse, computes the new pulse and supplies
the next transfer at that very gate. The end-to-end delay is less
than four terminal periods, independently of the program length.
-/
namespace Rule30.Transit.Router.Base
open Ruler Panel

def span : Base → List Bool → Nat
  | _,[] => 0
  | s,a::bs => 1+(s.child a).wait+span (s.child a) bs

def Chain : Base → List Bool → Bool → Row → Prop
  | s,[],b,x => s.Cell b x
  | s,a::bs,b,x =>
    let g := s.child a
    s.Link a (bs.headD b) x ∧ Chain g bs b (frame x (1+g.wait))

variable (s : Base) (bs : List Bool) (b : Bool)

theorem latency : s.span bs+4*s.p≤4*(s.descend bs).p := by
  induction bs generalizing s with
  | nil => simp [span,descend]
  | cons a bs ih =>
    let g := s.child a
    have u : g.e.period=2*s.p := rfl
    have k := g.length
    have c : g.c≤g.p := (g.e.timely g.i).2.1
    have d := g.timely.2
    have v := ih g
    rw [span,descend]
    change 1+g.wait+g.span bs+4*s.p≤4*(g.descend bs).p
    omega

private theorem pull {t : Nat} (v : s.p ∣ t+(1+s.wait)+1) :
    s.p ∣ s.stage b+1+t+1 := by
  rw [Nat.dvd_iff_mod_eq_zero,show t+(1+s.wait)+1=s.wait+(t+2) by omega,
    Nat.add_mod,s.residue b,← Nat.add_mod] at v
  rw [Nat.dvd_iff_mod_eq_zero,show s.stage b+1+t+1=s.stage b+(t+2) by omega]
  exact v

private theorem decompose : bs++[b]=bs.headD b::(bs++[b]).tail := by cases bs <;> rfl

theorem connection {t : Nat} (v : (s.descend bs).p ∣ t+s.span bs+1) :
    s.Chain bs b (frame (s.descend (bs++[b])).e.seed t) ∧
      s.p ∣ (s.child (bs.headD b)).lag (bs++[b]).tail+t+1 := by
  induction bs generalizing s t with
  | nil =>
    rw [descend,span,Nat.add_zero] at v
    exact ⟨(s.live b t).cell v,by simpa [lag] using v⟩
  | cons a bs ih =>
    let g := s.child a
    let c := bs.headD b
    let tail := (bs++[b]).tail
    let k := (g.child c).lag tail
    let x := frame (s.descend ((a::bs)++[b])).e.seed t
    rw [descend,span,← Nat.add_assoc t] at v
    have u := ih g (t:=t+(1+g.wait)) v
    have w : g.p ∣ k+t+(1+g.wait)+1 := by rw [Nat.add_assoc k];exact u.2
    have on : g.p ∣ g.stage c+1+(k+t)+1 := g.pull c w
    have z : g.Live c x (k+t) := by
      unfold x
      rw [List.cons_append,descend,decompose bs b]
      exact g.stage_live [] c tail t
    have q : g.lag (bs++[b])+t=g.stage c+1+(k+t) := by
      rw [decompose bs b,lag,Nat.add_assoc]
    have y : s.Live a x (g.stage c+1+(k+t)) := by
      rw [← q]
      exact s.stage_live [] a (bs++[b]) t
    have l : s.p ∣ g.p :=
      Nat.dvd_trans (Nat.dvd_mul_left _ 2) (Nat.dvd_mul_right _ (2^g.i))
    constructor
    · refine ⟨s.linked a c y z on,?_⟩
      change g.Chain bs b (frame x (1+g.wait))
      unfold x
      rw [← add]
      exact u.1
    change s.p ∣ g.lag (bs++[b])+t+1
    rw [q]
    exact Nat.dvd_trans l on

end Rule30.Transit.Router.Base

namespace Rule30.Transit.Router
open Ruler

def latency (bs : List Bool) := root.span (records bs)

theorem quick (bs : List Bool) : latency bs<4*(core bs).p := by
  have a := root.latency (records bs)
  have b := root.positive
  unfold latency core
  omega

theorem chain (bs : List Bool) (b d : Bool) (h n : Nat)
    (le : latency bs≤(core bs).p*n) :
    let x := seed bs b d h
    let t := (core bs).p*n-latency bs
    root.Chain (records bs) b (frame x t) ∧
      frame (frame x t) (latency bs)=
        seed bs b (d ^^ Junction.odd n) (h+(n+(d ^^ b).toNat)/2) := by
  let g := core bs
  let k := g.tick (rank b d h)
  let t := g.p*n-latency bs
  have e : t+latency bs=g.p*n := Nat.sub_add_cancel le
  constructor
  · have u : g.p ∣ k+t+latency bs+1 := by
      rw [show k+t+latency bs+1=k+1+g.p*n by omega,show k+1=_ from g.next (rank b d h)]
      exact Nat.dvd_add (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)
    rw [shape,← add]
    exact (root.connection (records bs) b (t:=k+t) u).1
  rw [← add,e,trajectory]

theorem forever (bs : List Bool) (b d : Bool) (h n : Nat) (a : 4≤n) :
    root.Chain (records bs) b
      (frame (seed bs b d h) ((core bs).p*n-latency bs)) := by
  have le := Nat.mul_le_mul_left (core bs).p a
  have l := quick bs
  exact (chain bs b d h n (by omega)).1

end Rule30.Transit.Router
