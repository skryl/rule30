import Rule30.GridRevisitMajorityHigherShiftWordEvents

/-!
Follow the actual moving pair from initial contact, through
an arbitrarily long blank prefix, across the whole word, and
through the last normal beat. Its result is the disjunction of
all the actual failures on this trajectory.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Shift.Word
open Diagonal (Tape)
open Diagonal.Packets (readAt)
open Triple (failed)
open HiddenTile.Relay (put)
set_option maxHeartbeats 1000000
set_option Elab.async false

def span (r : Nat) := 2*r+1
def beginAt (r : Nat) := 1+span r
def duration (r : Nat) (w : List Bool) := beginAt r+(age w+1)
def emits (w : List Bool) (b : Bool) := found w || b
def offset (r : Nat) (u : List Bool) := beginAt r+age u
def image (r : Nat) (w : List Bool) (f : Tape) := stage (span r) (stream w f)

structure Route (x : Row) (p : Int) (b : Bool) (r : Nat) (w : List Bool) (f : Tape) : Prop where
  initial : failed x p ↔ b=true
  motion : Motion (run x 1) (p-1) b (span r) (stream w f)

variable {x : Row} {p : Int} {a b : Bool} {u w : List Bool} {f : Tape} {r t : Nat}

theorem start (h : Entry x p b (image r w f)) : Route x (p+2) b r w f := by
  refine ⟨h.breaks,?_⟩
  rw [show p+2-1=p+1 by omega]
  exact h.motion

theorem Route.ready (h : Route x p b r w f) :
    Ready (run x (beginAt r)) (p-↑(beginAt r)) b w f := by
  have e := h.motion
  have z := e.output (by unfold span;omega) (Nat.le_refl _)
  have q := (e.cut (Nat.le_refl _)).incoming
  rw [Nat.sub_self,show series 0 (stream w f)=stream w f by funext i;simp [series]] at q
  rw [phase,show Triple.odd (span r)=true by simp [Triple.odd,span,Nat.add_mod],
    Bool.xor_true] at z
  rw [beginAt,run_add,show p-↑(1+span r:Nat)=p-1-↑(span r) by omega]
  exact ⟨z,q⟩

theorem Route.early (h : Route x p b r w f) (l : 0<t) (e : t<beginAt r) : ¬broken x p t := by
  rw [show t=1+(t-1) by omega,broken_add]
  exact h.motion.normal (by unfold beginAt at e;omega)

theorem Route.events (h : Route x p b r w f) (l : t<duration r w) :
    broken x p t ↔ (t=0 ∧ b=true) ∨ ∃u v,w=u++true::v ∧ t=offset r u := by
  by_cases a : t=0
  · rw [a,broken,run,Int.natCast_zero,Int.sub_zero,h.initial]
    exact ⟨fun z=>.inl ⟨rfl,z⟩,fun z=>by
      rcases z with ⟨_,d⟩|⟨u,v,_,q⟩
      · exact d
      unfold offset beginAt at q;omega⟩
  by_cases g : t<beginAt r
  · refine ⟨fun z=>False.elim (h.early (by omega) g z),?_⟩
    rintro (⟨z,_⟩|⟨u,v,_,e⟩)
    · contradiction
    unfold offset at e;omega
  have y := h.ready.events (t:=t-beginAt r) (by unfold duration at l;omega)
  rw [←broken_add,show beginAt r+(t-beginAt r)=t by omega] at y
  rw [y]
  constructor
  · rintro ⟨u,v,e,d⟩
    exact .inr ⟨u,v,e,by unfold offset;omega⟩
  rintro (⟨z,_⟩|⟨u,v,e,q⟩)
  · contradiction
  exact ⟨u,v,e,by unfold offset at q;omega⟩

theorem Route.hit (h : Route x p b r w f) :
    (∃t,t<duration r w ∧ broken x p t) ↔ emits w b=true := by
  rw [emits,Bool.or_eq_true,←h.ready.occurs]
  constructor
  · rintro ⟨t,l,e⟩
    by_cases z : t=0
    · rw [z,broken,run,Int.natCast_zero,Int.sub_zero] at e
      exact .inr (h.initial.mp e)
    by_cases d : t<beginAt r
    · exact False.elim (h.early (by omega) d e)
    exact .inl ⟨t-beginAt r,by unfold duration at l;omega,by
      rw [←broken_add,show beginAt r+(t-beginAt r)=t by omega];exact e⟩
  rintro (⟨t,l,e⟩|b)
  · exact ⟨beginAt r+t,by unfold duration;omega,(broken_add _ _ _ _).mpr e⟩
  exact ⟨0,by unfold duration;omega,by
    rw [broken,run,Int.natCast_zero,Int.sub_zero];exact h.initial.mpr b⟩

theorem Route.endAt (h : Route x p b r w f) :
    Line (run x (duration r w)) (p-↑(duration r w)) (false,emits w b) f := by
  rw [duration,run_add,show p-↑(beginAt r+(age w+1):Nat)=p-↑(beginAt r)-↑(age w+1:Nat) by omega]
  exact h.ready.exit

theorem Route.digit (h : Route x p b r (u++a::w) f) :
    let t := offset r u
    let y := run x (t+1)
    let j := p-↑(t+1:Nat)
    (broken x p t ↔ a=true) ∧ ¬broken x p (t+1) ∧
      (y j,y (j+1))=(a,emits u b) := by
  dsimp only
  rw [offset,Nat.add_assoc,broken_add,broken_add,run_add,
    show p-↑(beginAt r+(age u+1):Nat)=p-↑(beginAt r)-↑(age u+1:Nat) by omega]
  exact h.ready.atDigit

theorem Route.first (h : Route x p false r (u++true::w) f) (e : found u=false) :
    (∀t<offset r u,¬broken x p t) ∧ broken x p (offset r u) := by
  refine ⟨?_,h.digit.1.mpr rfl⟩
  intro t l
  by_cases a : t=0
  · rw [a,broken,run,Int.natCast_zero,Int.sub_zero,h.initial]
    decide
  by_cases g : t<beginAt r
  · exact h.early (by omega) g
  have q := (h.ready.earliest e).1 (t-beginAt r) (by unfold offset at l;omega)
  rwa [←broken_add,show beginAt r+(t-beginAt r)=t by omega] at q

theorem Route.replaced (h : Route x p b r (u++a::w) f) (c : Bool) :
    let t := offset r u+1
    let j := p-↑t
    let y := put (run x t) j c
    Line (run y (1+(age w+1))) (p-↑(duration r (u++a::w))) (false,emits w (c || emits u b)) f := by
  have g := (h.ready.replace c).exit
  dsimp only at *
  rw [offset,Nat.add_assoc,run_add x,run_add,
    show p-↑(beginAt r+(age u+1):Nat)=p-↑(beginAt r)-↑(age u+1:Nat) by omega,
    show p-↑(duration r (u++a::w))=p-↑(beginAt r)-↑(age u+1:Nat)-1-↑(age w+1:Nat) by
      unfold duration age;rw [List.length_append,List.length_cons];omega]
  exact g

end Rule30.Grid.Revisit.Majority.Higher.Shift.Word
