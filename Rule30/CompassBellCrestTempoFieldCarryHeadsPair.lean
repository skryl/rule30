import Rule30.CompassBellCrestTempoFieldCarryHeadsGrow

/-! The first and second occupied positions of each job are
consecutive cyclic tag commands, including when either bit is zero. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Heads
open Pulse (Word)
open Phase (parity)

def head (s : Entry) := (s.phase.val,s.tape.head?)
def pair (s : Entry) := (head s,head (CTS.next s))
def atPhase (q a : Bool) := phase a+(if q then 3 else 0)
def expect (q a b : Bool) :=
  ((atPhase q a,some a),(atPhase q a+1,some b))

theorem consecutive (q a b : Bool) (v : Word) :
    pair (cfg (atPhase q a) (a::b::v))=expect q a b := by
  rw [pair,pop,List.cons_append]
  cases q <;> cases a <;> rfl

theorem nextStep (w : Word) (i : Nat) : go (start w) (i+1)=CTS.next (go (start w) i) := by
  rw [plus]
  rfl

theorem dataPair (u v : Word) (b : Bool) :
    let w := u++b::v
    pair (go (start w) (command w u))=expect false (parity u) b := by
  dsimp only
  rw [(prefixPath u (b::v)).1,entry,blocks,block]
  exact consecutive false _ _ _

theorem finalPair (w : Word) :
    pair (go (start w) (command w w+3))=expect true (parity w) true := by
  have p := prefixPath w []
  rw [List.append_nil,entry,List.append_nil,blocks,List.nil_append,trailer,
    List.append_assoc] at p
  have h := blanks (phase (parity w)) 3
    (parity w::true::(z 27++(H++hs (mass false w))))
  rw [plus,p.1]
  exact (congrArg pair h.1).trans (consecutive true _ _ _)

theorem generatedHeads (u v : Word) (b : Bool) :
    let w := u++b::v
    (go (start w) (command w u)).tape.head?=some (parity u) ∧
      (go (start w) (command w u+1)).tape.head?=some b := by
  dsimp only
  have g := dataPair u v b
  rw [nextStep]
  exact ⟨congrArg (fun z => z.1.2) g,congrArg (fun z => z.2.2) g⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Heads
