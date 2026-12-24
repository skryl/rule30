import Rule30.CouplerStripeIgnitionGrowth

/-! The evolving word equals the entire physical region from
the last complete western pair to the last eastern high. A fixed
four-site command and its two responses occur within that region. -/
namespace Rule30.WriteChain.Ignition
open Strip
open Halo (Near Mark)
open Valve (Mode target guard device)
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def edge (v : Mode) (d q : Bool) (t : Nat) :=
  pairs v d q+place (word v d q) t

def data (v : Mode) (d q : Bool) (t : Nat) := evolve (word v d q) t

theorem boundsAt (v : Mode) (d q : Bool) (t : Nat) :
    17+t≤2*edge v d q t+(data v d q t).length ∧
    2*edge v d q t+(data v d q t).length≤21+t := by
  have := size v d q
  have := width (word v d q) t
  unfold edge data
  omega

private theorem later {x : Row} {w : Word} {i : Nat} (h : Paint x i w) (t : Nat) :
    Paint (run x t) (i+place w t) (evolve w t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [run,place,evolve,←Nat.add_assoc]
    apply Paint.pads
    have e : pad (skip (evolve w t)) (tick (evolve w t))=raw true (evolve w t) := join _
    rw [e]
    exact ih.next

def Frame (x : Row) (i : Nat) (w : Word) : Prop :=
  Paint x i w ∧ normal w ∧ Final true w

theorem picture (v : Mode) (d q : Bool) (t : Nat) :
    Frame (run (field v d q) (4+t)) (edge v d q t) (data v d q t) := by
  rw [run_add,prepare]
  obtain ⟨l,g⟩ := valid v d q
  refine ⟨later ?_ _,l.always t,g.always t⟩
  simpa only [Nat.zero_add] using
    (started (pad (pairs v d q) (word v d q))).pads

theorem Frame.unique {x : Row} {i j : Nat} {u w : Word}
    (p : Frame x i u) (q : Frame x j w) : i=j ∧ u=w :=
  p.1.unique p.2.1 p.2.2 q.1 q.2.1 q.2.2

def Response (x : Row) (t i : Nat) :=
  Mark (run x t) i true false ∧ run x (t+1) (2*↑i+3)=true ∧
  Mark (run x (t+2)) i false false ∧ run x (t+3) (2*↑i+3)=false ∧
  run x (t+4) (2*↑i+2)=true

theorem response {x : Row} {t i : Nat} (h : Mark (run x t) i true false) :
    Response x t i := by
  have p := h.relay
  have r := p.2.2.2.2 rfl
  have z := r.relay
  dsimp only at p z
  rw [show (2:Int)*↑i+2+1=2*↑i+3 by omega] at p z
  refine ⟨h,p.1,?_,?_,?_⟩
  · rw [run_add x t 2]
    exact r
  · rw [show t+3=t+2+1 by omega,run,run_add x t 2]
    exact z.1
  rw [show t+4=t+2+2 by omega,run_add x (t+2),run_add x t 2,z.2.2.1,z.1]
  rfl

theorem trigger {x : Row} {i : Nat} {w : Word} (h : Paint x i w) (p : Pair w true false) :
    Mark x i true false :=
  Halo.markOfPair h p (show Near x x (2*↑i+4) from fun _ _ => rfl) (Int.le_refl _)

end Rule30.WriteChain.Ignition
