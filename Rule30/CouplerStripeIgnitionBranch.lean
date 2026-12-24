import Rule30.CouplerStripeIgnitionTrace

/-! The low signal leaves only the empty word and a singleton.
A high signal starts an unbounded active interval with recurring
decisions. No clock, resets or later interventions are supplied. -/
namespace Rule30.WriteChain.Ignition
open Strip
open Halo (Near Mark)
open Valve (Mode target guard device)
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

theorem quiet (v : Mode) (t : Nat) :
    data v false false t=[true] ∨ data v false false t=[] := by
  unfold data
  induction t with
  | zero => exact Or.inl rfl
  | succ t ih =>
    rw [evolve]
    rcases ih with e|e <;> rw [e]
    · exact Or.inr rfl
    exact Or.inl rfl

theorem Frame.silent {x y : Row} {i : Nat} {w : Word} {b : Int}
    (p : Frame x i w) (s : w.length≤1) (e : Near y x b)
    (r : 2*↑i+3≤b) (j : Nat) : ¬Mark y j true false := by
  intro h
  have u : i=j := by
    rcases Nat.lt_trichotomy i j with l|l|l
    · rcases p.1.first p.2.1 with a|a <;>
        exact False.elim (a ((e _ (by omega)).symm.trans (h.1 _ (by omega))))
    · exact l
    exact False.elim (h.first.2 ((e _ (by omega)).trans (p.1.1 _ (by omega))))
  subst j
  have z := h.2.2.2.1
  rw [e _ r,show (2:Int)*↑i+3=2*↑i+1+↑(2:Nat) by omega,p.1.2,
    empty_above _ (by omega)] at z
  contradiction

theorem silent (v : Mode) (t j : Nat) :
    ¬Mark (run (field v false false) (4+t)) j true false := by
  have p := picture v false false t
  have s : (data v false false t).length≤1 := by
    rcases quiet v t with e|e <;> rw [e] <;> decide
  exact p.silent s (b:=2*↑(edge v false false t)+3) (fun _ _ => rfl) (Int.le_refl _) j

variable {v : Mode} {d q : Bool}

theorem growing (h : (d || q)=true) (k : Nat) :
    ∃m,∀t≥m,∀i w,Frame (run (field v d q) (4+t)) i w → k<w.length := by
  obtain ⟨m,g⟩ := (active (v:=v) h).growing k
  refine ⟨m,fun t l i w p => ?_⟩
  rw [(p.unique (picture v d q t)).2]
  exact g t l

theorem recurring (h : (d || q)=true) (k : Nat) :
    ∃t : Nat,11+k≤t ∧ k≤edge v d q t ∧ 2*edge v d q t+k<t ∧
      k<(data v d q t).length ∧ Pair (data v d q t) true false ∧
      Response (field v d q) (4+t) (edge v d q t) := by
  obtain ⟨t,l,a,g,c,p⟩ :=
    (active (v:=v) h).recurs (valid v d q).1 (11+2*pairs v d q+k)
  exact ⟨t,by omega,by unfold edge;omega,by unfold edge;omega,
    by unfold data;omega,p,response (trigger (picture v d q t).1 p)⟩

theorem decided (v : Mode) (d q : Bool) :
    run (field v d q) 10 17=true ↔
      ∃t≥11,∃i : Nat,Mark (run (field v d q) t) i true false := by
  rw [signal]
  constructor
  · intro h
    obtain ⟨t,l,_,_,_,_,g⟩ := recurring (v:=v) h 0
    exact ⟨4+t,by omega,_,g.1⟩
  rintro ⟨t,l,i,g⟩
  cases d <;> cases q <;> try rfl
  rw [show t=4+(t-4) by omega] at g
  exact False.elim (silent v _ i g)

end Rule30.WriteChain.Ignition
