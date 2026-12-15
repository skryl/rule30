import Rule30.ForwardLoomRelayAllFamily

/-! For every word beginning with one there is an explicit
same-control mate. The single promoted-head edit gives its answer
even off the original promise family. -/
namespace Rule30.ForwardLoom.RelayAll
open Rotor.Front.Pair.Compass.Queue.Flare

def mate (w : Word) := false::(if phase 0 (true::w)=1 then complement w else w)

theorem relation (w : Word) :
    (mate w).length=(true::w).length ∧
    ops (mate w)=ops (true::w) ∧ level (mate w)=level (true::w) := by
  have f : (mate w).length=(true::w).length := by
    rw [mate,List.length_cons,List.length_cons]
    split
    · rw [sizeComplement]
    rfl
  refine ⟨f,?_,by rw [level,level,f]⟩
  have q : phase 0 (mate w)=phase 0 (true::w) := by apply Fin.ext;dsimp only [phase];rw [f]
  rw [mate] at q ⊢
  rw [ops,ops,plan,plan,q]
  rcases phases (phase 0 (true::w)) with a|a|a <;> rw [a] <;> rfl

def edit (w : Word) :=
  let z := true::w
  let m := level z
  let i := Feed.coord (ops z) m (Feed.tap m)
  Copy.flip (run (code.row z) (Feed.promotion m)) i

theorem separate (w : Word) (i : Int)
    (e : i<Feed.coord (ops (true::w)) (level (true::w)) 9) :
    code.row (true::w) i=code.row (mate w) i := by
  obtain ⟨_,a,b⟩ := relation w
  rw [placed,placed,a,b,Feed.row,Feed.row,Feed.placed,Feed.placed,
    Feed.lower _ (by dsimp [Feed.delay,Toggle.due];omega) (Feed.relay _ _) i e,
    Feed.lower _ (by dsimp [Feed.delay,Toggle.due];omega) (Feed.relay _ _) i e]

theorem diagnostic (w : Word) :
    Prefix.alarm.eventually (edit w) ↔ marked (mate w) := by
  obtain ⟨_,a,b⟩ := relation w
  dsimp only [edit]
  rw [placed,←exact (mate w),placed,a,b]
  exact Feed.diagnostic _ _

theorem generated (w : Word) :
    let z := true::w
    let m := level z
    let i := Feed.coord (ops z) m (Feed.tap m)
    run (code.row z) (Relay.depth m+11) (i-1)=true ∧
    run (code.row z) (Feed.promotion m) i=false ∧
    (Prefix.alarm.eventually (edit w) ↔ marked (mate w)) := by
  dsimp only
  rw [placed]
  exact ⟨(Feed.edge _ _ _).1,(Feed.edge _ _ _).2,diagnostic w⟩

theorem pairedFamily (m : Nat) :
    mate (middle m++[false])=Relay.tape m false := by
  have e := (opening m true).2.2
  change phase 0 (true::(middle m++[false]))=1 at e
  rw [mate,if_pos e,last];rfl

end Rule30.ForwardLoom.RelayAll
