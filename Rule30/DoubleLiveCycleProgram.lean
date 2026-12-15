import Rule30.DoubleLiveCycleSetup

/-!
One seven-label program in both mechanisms. Transfer all of X into Y.
Transfer Y back into X with alternating labels. Halt on an even
return and start over at X on an odd return.
-/
namespace Rule30.Two.LiveCycle
open Rotor.Front.Pair.Compass.Growth.Counter
open Double.Live

inductive Label where
  | drain | addY | back (p : Bool) | addX (p : Bool) | stop
  deriving DecidableEq, Repr

def program : Label → Instr Label
  | .drain => .decX .addY (.back false)
  | .addY => .incY .drain
  | .back p => .decY (.addX p) (if p then .drain else .stop)
  | .addX p => .incX (.back (!p))
  | .stop => .halt

def entry : Transfer.PC → Label
  | .drain | .grow => .drain
  | .addY => .addY
  | .back p => .back p
  | .addX p => .addX p
  | .stop => .stop

def cycling : Stop.PC → Label
  | .test true _ => .drain
  | .put true _ => .addY
  | .test false b => .back (!b)
  | .put false b => .addX b
  | .stop => .stop

def early (s : Config Transfer.PC) : Config Label := ⟨entry s.pc,s.x,s.y⟩
def late (s : Config Stop.PC) : Config Label := ⟨cycling s.pc,s.x,s.y⟩

theorem project (s : Config Transfer.PC) (a : s.pc≠.grow) :
    step program (early s)=early (step Transfer.program s) := by
  obtain ⟨pc,x,y⟩ := s
  cases pc <;> simp [early,entry,step,program,Transfer.program] at a ⊢
  all_goals split <;> first | rfl | contradiction | cases ‹Bool› <;> rfl

theorem finish (s : Config Transfer.PC) :
    stopped program (early s) ↔ stopped Transfer.program s := by
  obtain ⟨pc,x,y⟩ := s
  cases pc <;> simp [early,entry,stopped,program,Transfer.program]

theorem project_again (s : Config Stop.PC)
    (h : s.pc=.test true false → s.x≠0) :
    step program (late s)=late (step Stop.program s) := by
  obtain ⟨pc,x,y⟩ := s
  cases pc with
  | stop => rfl
  | put p q => cases p <;> cases q <;> rfl
  | test p q =>
    cases p <;> cases q <;> simp [late,cycling,step,program,Stop.program] at h ⊢
    all_goals split <;> first | rfl | contradiction

variable {n : Nat} {p : Stop.Visit} {x : Row} {r : Int}

theorem Ring.again (h : Ring n p x r) (b : n%2=1) :
    let q := layout n
    step program (late (Stop.report q 0 p))=late (Stop.report q 0 (Stop.next q 0 p)) := by
  dsimp only
  rw [Stop.instruction _ _ h.valid]
  apply project_again
  intro bad z
  cases p with
  | stop => exact h.active
  | move j o s =>
    let q := layout n
    have k : q.start 0≤s ∧ s≤q.finish 0 := ⟨h.valid.1,h.valid.2.1⟩
    have size : q.finish 0=q.start 0+2*n := q.size 0
    change (Stop.report q 0 _).pc=_ at bad
    change (Stop.report q 0 _).x=_ at z
    cases o <;> cases a : Stop.odd (s-q.start 0) <;>
      simp [Stop.report,Stop.state,a] at bad z <;> simp [Stop.odd] at bad a <;> omega

def mass (s : Config Transfer.PC) :=
  s.x+s.y+match s.pc with
  | .addX _ | .addY => 1
  | _ => 0

def remain (s : Config Transfer.PC) : Nat :=
  match s.pc with
  | .drain => 64*(2*s.x+s.y+2)+59
  | .addY => 64*(2*s.x+s.y+4)+58
  | .back _ => 64*s.y+57
  | .addX _ => 64*(s.y+1)+56
  | .grow | .stop => 0

theorem spacing {s : Config Transfer.PC} (h : Transfer.Rel s x)
    (a : s.pc≠.grow) (g : ¬stopped Transfer.program s) :
    let v := step Transfer.program s
    mass v=mass s ∧ remain s=(Transfer.cue x).2+remain v := by
  have e := Transfer.live h
  rw [Transfer.cue,Transfer.label h]
  obtain ⟨pc,i,j⟩ := s
  cases pc with
  | grow => contradiction
  | stop => exact False.elim (g rfl)
  | drain =>
    change x (-121)=decide (i=0) at e
    by_cases p : i=0
    · subst i;simp [mass,remain,step,Transfer.program,Transfer.follow,e];omega
    simp [mass,remain,step,Transfer.program,Transfer.follow,e,p];omega
  | back b =>
    change x (-121)=(b ^^ decide (0<j)) at e
    by_cases p : j=0
    · subst j
      cases b <;> simp [mass,remain,step,Transfer.program,Transfer.follow,e]
    have v : 0<j := by omega
    cases b <;> simp [mass,remain,step,Transfer.program,Transfer.follow,e,p,v] <;> omega
  | _ => simp [mass,remain,step,Transfer.program,Transfer.follow];omega

end Rule30.Two.LiveCycle
