import Rule30.ForwardLoomFeedTrial

/-! Reachability on the full input language of the Relay program.
An unmarked pass emits tokens T=1 from slot zero and U=01 from
slot two. The next pass need only inspect these tokens. -/
namespace Rule30.ForwardLoom.RelayAll
open Rotor.Front.Pair.Compass.Queue.Flare
open Relay (program target)
open CTS (next)

abbrev Word := List Bool
abbrev Phase := Fin 3

def cfg (p : Phase) (w : Word) : CTS.Config program := ⟨p,w⟩
def Reach (p : Phase) (w : Word) := Halts next target.marked (cfg p w)

theorem phases (p : Phase) : p=0 ∨ p=1 ∨ p=2 := by
  revert p
  decide

theorem pop (p : Phase) (b : Bool) (w : Word) :
    Reach p (b::w) ↔ (p=1 ∧ b=true) ∨ Reach (p+1) (w++target.emit p b) := by
  have step : next (cfg p (b::w))=cfg (p+1) (w++target.emit p b) := by
    cases b <;> simp [cfg,next,Plan.Target.emit] <;> first | rfl | exact ⟨rfl,rfl⟩
  have mark : target.marked (cfg p (b::w)) ↔ p=1 ∧ b=true := by
    simp only [Plan.Target.marked,cfg,List.head?_cons,Option.some.injEq]
    rfl
  rw [Reach,Reach,Halts,Halts,←step,←mark]
  constructor
  · rintro ⟨_|k,h⟩
    · exact Or.inl h
    exact Or.inr ⟨k,h⟩
  rintro (h|⟨k,h⟩)
  · exact ⟨0,h⟩
  exact ⟨k+1,h⟩

theorem empty (p : Phase) : ¬Reach p [] := by
  rintro ⟨t,h⟩
  induction t with
  | zero => cases h.2
  | succ t ih => exact ih h

def token (b : Bool) : Word := if b then [false,true] else [true]
def unpack (w : Word) := w.flatMap token

theorem single (p : Phase) (b : Bool) (z : Word) :
    Reach p (token b++z) ↔
      ((p=0 ∧ b=true) ∨ (p=1 ∧ b=false)) ∨
        Reach (if b then p+2 else p+1) (z++token (if p=2 then !b else b)) := by
  rcases phases p with rfl|rfl|rfl <;> cases b <;>
    simp only [token,Bool.false_eq_true,ite_false,ite_true,List.cons_append,List.nil_append,pop] <;>
    simp [Plan.Target.emit,target,program,show (2:Fin 3).val=2 by decide] <;> rfl

def phase (p : Phase) (w : Word) : Phase := ⟨(p.val+w.length)%3,by omega⟩

def writes (p : Phase) : Word → Word
  | [] => []
  | b::w => if b then decide (p=2)::writes (p+1) w else writes (p+1) w

def direct (p : Phase) : Word → Bool
  | [] => false
  | b::w => (p==1 && b) || direct (p+1) w

theorem move (p : Phase) (b : Bool) (w : Word) :
    phase p (b::w)=phase (p+1) w := by
  apply Fin.ext
  simp only [phase,List.length_cons,Fin.val_add,show (1:Fin 3).val=1 by decide]
  omega

theorem output (p : Phase) : target.emit p true=token (decide (p=2)) := by
  rcases phases p with rfl|rfl|rfl <;> rfl

theorem sweep (p : Phase) (w z : Word) :
    Reach p (w++z) ↔ direct p w=true ∨ Reach (phase p w) (z++unpack (writes p w)) := by
  induction w generalizing p z with
  | nil =>
    have h : phase p []=p := by apply Fin.ext;dsimp [phase];omega
    simp [writes,direct,h,unpack]
  | cons b w ih =>
    rw [List.cons_append,pop,List.append_assoc,ih,move,writes,direct]
    cases b <;> simp [output,show target.emit p false=[] from rfl,unpack,List.append_assoc,or_assoc]

theorem first (w : Word) :
    Reach 0 w ↔ direct 0 w=true ∨ Reach (phase 0 w) (unpack (writes 0 w)) := by
  simpa using sweep 0 w []

end Rule30.ForwardLoom.RelayAll
