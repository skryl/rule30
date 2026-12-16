import Rule30.WatchHeadCanalTwinNorFIFOFamily

/-! Two independently selected data blocks now generate the two
variable bits of the later cyclic tag tape. The intervening drain
consumes an arbitrary number of generated zero triples. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.FIFO
open Rule30.CyclicScan.Twin (Bits)
open Compass.Pulse (Word)
open Write (consumed appended eval letter)
set_option Elab.async false

theorem double (a b : Bool) (u : Word) :
    Fits [Write.command Write.send,Write.command Write.send] (initial a b)
      ((letter a++(letter b++letter true))++u) (letter true++(u++[a,b])) := by
  simp only [List.append_assoc]
  rw [Fits]
  refine ⟨letter b++(letter true++u),?_,?_⟩
  · cases a <;> rfl
  rw [Fits]
  refine ⟨letter true++(u++[a]),?_,?_⟩
  · rw [List.append_assoc,List.append_assoc]
    cases a <;> cases b <;> rfl
  rw [Fits,List.append_assoc,List.append_assoc]
  cases a <;> cases b <;> rfl

theorem sent (n : Nat) (a b : Bool) :
    Fits (sends n) (initial a b) (tape n a b) (pending n a b) := by
  apply (fill (3*n) (letter a++(letter b++letter true)) (initial a b)).thenDo
  rw [zeroEval]
  exact double a b _

theorem flushed (n : Nat) (a b : Bool) :
    Fits (finish n) (b,a) (pending n a b) [a,b,true] := by
  rw [finish,Fits]
  refine ⟨blank (3*n)++[a,b],rfl,?_⟩
  rw [List.append_assoc]
  exact drainZeros n [a,b,true] (!a,!b)

theorem fitted (n : Nat) (a b : Bool) :
    Fits (code n) (initial a b) (tape n a b) [a,b,true] := by
  apply (sent n a b).thenDo
  rw [evalSends]
  exact flushed n a b

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.FIFO
