import Rule30.DoubleRelayBobbinTrackQuietSpareLive

/-! Diagnostic perturbations of two cells at even ticks. At each
chosen site one can toggle the bit or leave the cell unchanged.
No replacement of the plate or the remaining orbit is needed. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Spare
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false

abbrev Edits := List (Bool × Bool)

def tally (b u : Bool) : Edits → Bool × Bool
  | [] => (b,u)
  | p::ps => tally (b ^^ p.1) (u ^^ p.2) ps

def play (m n : Nat) : Edits → Nat → Row → Nat → Row
  | [],_,x,s => run x s
  | p::ps,i,x,s =>
    let y := toggle m n i x p
    if s<2 ∨ ps=[] then run y s else play m n ps (i+1) (run y 2) (s-2)

def hear (i : Nat) (y : Nat → Row) (s : Nat) :=
  if s<2*i then Welcome.field s 73 else y (s-2*i) 73

variable {m n i : Nat} {b u : Bool} {x : Row}

theorem Live.first (h : Live x m n i b u) (s : Nat) (l : s<2) :
    run x s 73=Welcome.field (2*i+s) 73 := by
  have t := h.bound
  have d := (Welcome.far (duration m) n).2.1
  have k : 73<ray m n i+↑s := by
    unfold ray entry Solo.Gate.entry
    unfold Solo.Gate.bound at d
    omega
  have e := h.lower s (by unfold duration;omega) (73-(ray m n i+↑s)) (by omega)
  rw [atRay,atRay,show ray m n i+↑s+(73-(ray m n i+↑s))=73 by omega,
    show entry m n+↑(2*i+s:Nat)+(73-(ray m n i+↑s))=73 by unfold ray;omega] at e
  rw [e]
  exact Welcome.before (duration m) n (dummy m n) _ (by unfold duration;omega)

theorem Live.continue (h : Live x m n i b u) (p : Bool × Bool) (ps : Edits) (a : ps≠[]) :
    hear i (play m n (p::ps) i x)=hear (i+1) (play m n ps (i+1) (run (toggle m n i x p) 2)) := by
  funext s
  rw [hear,hear]
  by_cases z : s<2*i
  · rw [if_pos z,if_pos (by omega)]
  rw [if_neg z,play]
  by_cases g : s<2*(i+1)
  · rw [if_pos g,if_pos (Or.inl (by omega)),(h.edit p).first _ (by omega),
      Nat.add_sub_of_le (by omega)]
  rw [if_neg g,if_neg (show ¬(s-2*i<2 ∨ ps=[]) by rintro (q|q); omega; exact a q),show s-2*i-2=s-2*(i+1) by omega]

def Echo (m n i : Nat) (r : Nat → Row) (a : Bool × Bool) :=
  ∃y : Row,hear i r=Welcome.line y ∧ Output y m n (a.1 == a.2) ∧
    ∀s,2*m≤s → r (s-2*i)=run y s

theorem Live.echo (h : Live x m n i b u) : Echo m n i (run x) (b,u) := by
  obtain ⟨z,j,d⟩ := h.tail
  obtain ⟨y,c,e,g⟩ := h.toCurrent.view d
  rw [pulse,near h.bound,h.mark,h.next,vote] at e
  refine ⟨y,c,?_,?_⟩
  · cases b <;> cases u <;> simpa using e
  intro s l
  have t := h.bound
  rw [←g,←run_add,Nat.add_sub_of_le (by omega)]

theorem Live.reflect (h : Live x m n i b u) (ps : Edits) (l : i+ps.length≤m+1) :
    Echo m n i (play m n ps i x) (tally b u ps) := by
  induction ps generalizing i b u x with
  | nil =>
    have e : play m n [] i x=run x := by funext s;rw [play]
    rw [e]
    exact h.echo
  | cons p ps ih =>
    rw [tally]
    by_cases a : ps=[]
    · subst ps
      have e : play m n [p] i x=run (toggle m n i x p) := by funext s;simp [play]
      rw [e]
      exact (h.edit p).echo
    have d : 0<ps.length := List.length_pos_iff.mpr a
    rw [List.length_cons] at l
    obtain ⟨y,c,e,g⟩ := ih ((h.edit p).wait (by omega)) (by omega)
    refine ⟨y,(h.continue p ps a).trans c,e,?_⟩
    intro s t
    rw [play,if_neg (show ¬(s-2*i<2 ∨ ps=[]) by rintro (q|q); omega; exact a q),
      show s-2*i-2=s-2*(i+1) by omega,g s t]

theorem Live.replay (h : Live x m n i b u) (ps : Edits) (l : i+ps.length≤m+1) :
    (∃s,Welcome.five (hear i (play m n ps i x)) s) ↔ (tally b u ps).1=(tally b u ps).2 := by
  obtain ⟨y,c,e,_⟩ := h.reflect ps l
  rw [c]
  change Welcome.seen y ↔ _
  rw [e.1,beq_iff_eq]

theorem replay (m n : Nat) (b u w : Bool) (z : Row) (ps : Edits) (l : ps.length≤m+1) :
    (∃s,Welcome.five (fun t => play m n ps 0 (device m n b u true w z) t 73) s) ↔
      (tally b u ps).1=(tally b u ps).2 := by
  have e := (Live.start m n b u w z).replay ps (by omega)
  simpa [hear] using e

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Spare
