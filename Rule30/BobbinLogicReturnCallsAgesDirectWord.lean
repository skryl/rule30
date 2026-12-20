import Rule30.BobbinLogicReturnCallsAgesDirect

/-! On the direct echo middle word the two normalized branch outputs
have one unknown common word, followed by exactly one or three twos.
The third trial, starting two cursor positions earlier, erases all
highs. These tests do not use any last word or stack content. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Unframed
open Tail
open Drift (Sends)
open Action (act below)
set_option Elab.async false
set_option maxRecDepth 12000

def word (c : Program) := (send 0 c.middle).ones
def initial (b : Bool) (w : Tape) := if b then w else Normal.move 4 w
def start (b : Bool) := (active b).tail++[0]
def stop (b : Bool) := (passive b).tail++[1]
def sourceEnd := (Direct.output none 0).tail
def targetEnd := (Direct.passive none 0 1).tail

variable {c t : Program}

theorem first (g : Direct.Echoes c t) : Sends [0] c.middle [1] (word c) := by
  have a : act c.middle (0::(active true).tail)=1::(passive true).tail := (loop g true).1
  exact ⟨congrArg (fun p => [p]) (List.cons.inj a).1,rfl⟩

theorem one (g : Direct.Echoes c t) (n : Nat) :
    Sends [0] (c.middle++Reel.ticks 2 n) [1] (word c++Reel.ticks 2 n) :=
  (first g).join (Reel.copies (Tail.fixed 1) n)

theorem normalized (g : Direct.Echoes c t) (b : Bool) :
    Sends (start b) (initial b (word c)) (stop b) (word c++Reel.ticks 2 (digit b)) := by
  have k : Sends ((active b).tail) (initial b (word c)) ((passive b).tail)
      (c.middle++Reel.ticks 2 (digit b)) := by
    cases b
    · have v : Sends (4::(active false).tail) c.middle (0::(passive false).tail)
          (c.middle++Reel.ticks 2 (digit false)) := loop g false
      have m := Seed.remove v
      have e : (send 4 c.middle).ones=initial false (word c) := Normal.uniform c.middle 4
      rw [e] at m
      exact m
    have v : Sends (0::(active true).tail) c.middle (1::(passive true).tail)
        (c.middle++Reel.ticks 2 (digit true)) := loop g true
    exact Seed.remove v
  exact k.thenRun (one g (digit b))

theorem empty (g : Direct.Echoes c t) :
    Sends sourceEnd (Normal.move 3 (word c)) targetEnd [] := by
  have h : Sends (3::sourceEnd) c.middle (4::targetEnd) [] := erased g
  have m := Seed.remove h
  have e : (send 3 c.middle).ones=Normal.move 3 (word c) := Normal.uniform c.middle 3
  rw [e] at m
  exact m

theorem carryTail : ∃u,Sends u [0] targetEnd unitWord := by
  have g : Sends (Direct.passive none 0 1) [2] (Direct.passive none 0 1) unitWord :=
    Direct.push none 0 1 1
  refine ⟨targetEnd,?_⟩
  have r : Sends (4::targetEnd) [2] (4::targetEnd) unitWord := g
  exact Seed.remove r

theorem barred (g : Direct.Echoes c t) : ¬Edge.Ends (word c) [2] := by
  rintro ⟨v,x⟩
  have a : Edge.Ends (Normal.move 3 (word c)) [0] := by
    rw [x,Normal.move,List.map_append]
    exact ⟨_,rfl⟩
  obtain ⟨_,k⟩ := carryTail
  have r := (Edge.edge k (empty g) a).size
  exact (show ¬unitWord.length≤0 by decide) r

def required (w : Tape) :=
  Sends sourceEnd (Normal.move 3 w) targetEnd [] ∧
  ∀b,Sends (start b) (initial b w) (stop b) (w++Reel.ticks 2 (digit b))

instance (w : Tape) : Decidable (required w) := by
  unfold required Sends
  infer_instance

theorem needed (g : Direct.Echoes c t) : required (word c) :=
  ⟨empty g,normalized g⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Unframed
