import Rule30.CouplerStripeIgnitionDecode

/-! Two actual cells written just after the 0010 test select
the four-tick outcome. The finite word length and the number of
complete western pairs change according to that choice. -/
namespace Rule30.WriteChain.Ignition
open Strip
open Halo (Near Mark)
open Valve (Mode target guard device)
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def pick (x : Row) (i : Nat) : Port :=
  if x (2*↑i+5) then .high else if x (2*↑i+6) then .clear else .ready

def Choice (v : Mode) (d q : Bool) (t : Nat) (p : Port) :=
  let x := field v d q
  let i := edge v d q t
  let w := data v d q t
  Response x (4+t) i ∧
  edge v d q (t+2)=i ∧ (data v d q (t+2)).length=w.length+2 ∧
  pick (run x (4+(t+2))) i=p ∧ Exit w p ∧
  edge v d q (t+4)=i+shift p ∧ (data v d q (t+4)).length=w.length+change p ∧
  rewind (data v d q (t+4)) 4=w

variable {v : Mode} {d q : Bool} {t : Nat}

private theorem sizeAt (v : Mode) (d q : Bool) (t u : Nat) :
    edge v d q (t+u)=edge v d q t+place (data v d q t) u ∧
    (data v d q (t+u)).length+2*place (data v d q t) u=(data v d q t).length+u := by
  have a := width (word v d q) (t+u)
  have b := width (word v d q) t
  have c := width (evolve (word v d q) t) u
  rw [add] at a
  unfold edge data
  rw [add]
  exact ⟨by omega,c⟩

private theorem choose {x : Row} {i : Nat} {w : Word}
    (a : Paint x i (evolve w 2)) (h : Pair w true false) :
    pick x i=route w := by
  have p := a.2 4
  have q := a.2 5
  rw [show (2:Int)*↑i+1+↑(4:Nat)=2*↑i+5 by omega] at p
  rw [show (2:Int)*↑i+1+↑(5:Nat)=2*↑i+6 by omega] at q
  rw [pick,p,q,show evolve w 2=tick (tick w) by rfl,h.written.1,route]
  cases e : selector w with
  | true => rfl
  | false =>
    rw [h.written.2 e]
    cases atBit w 5 <;> rfl

theorem act (h : Pair (data v d q t) true false) :
    Choice v d q t (route (data v d q t)) := by
  have z := picture v d q t
  have b := sizeAt v d q t 2
  have s := h.delay4.before (show 2<4 by decide)
  rw [s,Nat.add_zero,Nat.mul_zero,Nat.add_zero] at b
  have u := (picture v d q (t+2)).1
  rw [b.1,show data v d q (t+2)=evolve (data v d q t) 2 from add _ t 2] at u
  obtain ⟨a,c,r⟩ := h.action z.2.1
  have g := (sizeAt v d q t 4).1
  rw [a] at g
  refine ⟨response (trigger z.1 h),b.1,b.2,choose u h,h.routed,g,?_,?_⟩
  · rw [show data v d q (t+4)=evolve (data v d q t) 4 from add _ t 4,c]
  rw [show data v d q (t+4)=evolve (data v d q t) 4 from add _ t 4,r]

theorem Frame.command {x y : Row} {i j : Nat} {w : Word} {b : Int}
    (p : Frame x i w) (e : Near y x b) (r : 2*↑i+4≤b) :
    Mark y j true false ↔ j=i ∧ Pair w true false := by
  constructor
  · intro h
    have u : j=i := by
      rcases Nat.lt_trichotomy i j with l|l|l
      · rcases p.1.first p.2.1 with a|a <;>
          exact False.elim (a ((e _ (by omega)).symm.trans (h.1 _ (by omega))))
      · exact l.symm
      exact False.elim (h.first.2 ((e _ (by omega)).trans (p.1.1 _ (by omega))))
    subst j
    have z (k : Nat) (l : k≤3) : atBit w k=y (2*↑i+1+↑k) :=
      (p.1.2 k).symm.trans (e _ (by omega)).symm
    refine ⟨rfl,⟨?_,?_⟩,?_,?_⟩
    · simpa using (z 0 (by decide)).trans (by simpa using h.2.1)
    · rw [z 1 (by decide),show (2:Int)*↑i+1+↑(1:Nat)=2*↑i+2 by omega,h.2.2.1]
    · rw [z 2 (by decide),show (2:Int)*↑i+1+↑(2:Nat)=2*↑i+3 by omega,h.2.2.2.1]
    rw [z 3 (by decide),show (2:Int)*↑i+1+↑(3:Nat)=2*↑i+4 by omega,h.2.2.2.2]
  rintro ⟨rfl,h⟩
  exact Halo.markOfPair p.1 h e r

end Rule30.WriteChain.Ignition
