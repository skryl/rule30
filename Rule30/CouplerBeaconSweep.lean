import Rule30.CouplerBeaconCommand

/-! All true-half sweeps qualify. Neither a prediction of the
eventual stopping command nor knowledge of the controller lane
is required to choose the binary sweeps. -/
namespace Rule30.Coupler.Beacon
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Track
set_option maxHeartbeats 390000
set_option maxRecDepth 7000
set_option Elab.async false

variable {α : Type} (a : Alphabet α) (c : Controller α)
open Rotor.Front.Pair.Compass
open Queue.Flare.Focus.Path (state)
open Return (table prog begin atStep out standing)
open Weave (Machine clock)

variable {w : List α} {u v : Word} {h : Nat}

theorem preceding (P u : Word) (h : Nat) (l : u.length%2^(h+2)=2^h) {i : Nat} (g : i≤h) :
    ((machine P).state (false,u) i).1=false := by
  have e : u.length=2^i*(2^(h-i)*(4*(u.length/2^(h+2))+1)) := by
    rw [←Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le g,Nat.mul_succ,←Nat.mul_assoc,
      ←(quarters h).1,←l]
    exact (Nat.div_add_mod _ _).symm
  obtain ⟨t,s,_,_⟩ := down P u i _ e
  rw [s]

theorem advance {P : Word} {i j : Nat} {x y : Word}
    (e : (machine P).state (false,u) i=(false,x))
    (z : (machine P).state (false,x) j=(true,y)) :
    (machine P).state (false,u) (i+j)=(true,y) := by
  rw [Machine.advance,e,z]

def Safe (w : List α) :=
  ∀n,iterateSource (Track.step c) w n≠[] → Ready c (iterateSource (Track.step c) w n)

def Reports (P u : Word) :=
  ∃k v,(machine P).state (false,u) k=(true,v) ∧ v[cell a]?=some false

theorem next {t : Word} (p : Pass a c w u h t) (e : kind c w≠.halt) :
    a.Represents c (Track.step c w) (Select (a.program c) u h) := by
  have f := p.output
  rwa [Outcome,if_neg e] at f

theorem highOnly (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    (r : a.Represents c w u) (f : Safe c w)
    (d : ¬Halts (Track.step c) (·=[]) w)
    (k : Nat) (x : (machine (a.program c)).state (false,u) k=(true,v)) :
    v[cell a]?=some true := by
  induction k using Nat.strongRecOn generalizing w u with
  | ind k ih =>
    obtain ⟨h,t,p⟩ := command a c ne (w:=w) (f 0 (a.active c r)) r
    have e : kind c w≠.halt := by
      intro z
      exact d ⟨1,by rw [iterateSource,iterateSource,Track.step,z]⟩
    have l : h<k := by
      apply Nat.lt_of_not_le;intro m
      have z := preceding (a.program c) u h p.height m
      rw [x] at z
      contradiction
    rcases Nat.eq_or_lt_of_le l with y|y
    · rw [←y,p.register] at x
      rw [←(Prod.mk.inj x).2,p.reads,bit,decide_eq_true e]
    refine ih (k-(h+2)) (by omega) (next a c p e) (fun n => f (n+1)) ?_ ?_
    · rintro ⟨n,z⟩
      exact d ⟨n+1,z⟩
    rw [←p.finish,←Machine.advance,Nat.add_sub_of_le (by omega)]
    exact x

theorem reports (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    (r : a.Represents c w u) (f : Safe c w) :
    Reports a (a.program c) u ↔ Halts (Track.step c) (·=[]) w := by
  constructor
  · rintro ⟨k,v,x,l⟩
    apply Classical.byContradiction
    intro d
    rw [highOnly a c ne r f d k x] at l
    contradiction
  rintro ⟨n,z⟩
  induction n generalizing w u with
  | zero => exact False.elim (a.active c r z)
  | succ n ih =>
    obtain ⟨h,t,p⟩ := command a c ne (w:=w) (f 0 (a.active c r)) r
    by_cases e : kind c w=.halt
    · exact ⟨_,_,p.register,by rw [p.reads];simp [bit,e]⟩
    obtain ⟨j,y,hj,vj⟩ := ih (next a c p e) (fun i => f (i+1)) z
    exact ⟨_,_,advance p.finish hj,vj⟩

end Rule30.Coupler.Beacon
