import Rule30.BobbinLogicTailMirrorPending

/-! The marker installer need not know the remaining timer word,
its depth, or the two expiration dates. Five ordinary sweeps after
a coincidence, the entire installed successor precedes the timer. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Release.Race.Pending
set_option Elab.async false

def encoded3 (u : Tape) := u.flatMap second ++ [3,3,3]
def encoded4 (u : Tape) := u.flatMap higher ++ [3,3,3]
def markers (u : Tape) := u.flatMap first
def code (u : Tape) := markers (encoded4 (encoded3 u))

theorem legal (u : Tape) : Over West (code u) := by
  intro i h
  obtain ⟨d,_,e⟩ := List.mem_flatMap.mp h
  exact (show ∀d i,i∈first d → West i by decide +kernel) d i e

theorem active (u : Tape) : code u≠[] := by
  rw [code,markers,encoded4,List.flatMap_append]
  exact fun h => (show [3,3,3].flatMap first≠[] by decide) (List.append_eq_nil_iff.mp h).2

theorem atZero (u : Tape) : send 0 ((markers u).map lit)=⟨0,u⟩ := by
  induction u with
  | nil => rfl
  | cons d u ih =>
    rw [markers,List.flatMap_cons,List.map_append,send.append]
    have e := (show ∀i,send 0 ((first i).map lit)=⟨0,[i]⟩ by decide +kernel) d
    rw [e]
    exact congrArg (pre [d]) ih

theorem atFour (u : Tape) : send 4 (encoded4 u)=⟨2,u⟩ := by
  rw [encoded4,send.append,peel]
  change State.mk 2 (u++[])=_
  rw [List.append_nil]

theorem atThree (u : Tape) : send 3 (encoded3 u)=⟨1,u⟩ := by
  induction u with
  | nil => rfl
  | cons d u ih =>
    rw [encoded3,List.flatMap_cons,List.append_assoc,send.append]
    have e := (show ∀i,send 3 (second i)=⟨3,[i]⟩ by decide +kernel) d
    rw [e]
    exact congrArg (pre [d]) ih

theorem stitch {p q r : Digit} {x y u v w z : Tape}
    (g : send p x=⟨q,y⟩) (j : send q u=⟨r,v⟩) (l : send r w=⟨r,z⟩) :
    turn ⟨p,x++(u++w)⟩=⟨r,y++(v++z)⟩ := by
  rw [turn,send.append,g]
  change pre _ (send q (u++w))=_
  rw [send.append,j]
  exact congrArg (pre y) (congrArg (pre v) l)

theorem crossed (u : Tape) (n : Nat) {v : Tape} (h : Over low v) :
    turns ⟨1,memory (idleAge n+1) (code u)++(stage0++v.map a)⟩ 4=
      ⟨3,encoded3 u++(stage4++v)⟩ := by
  obtain ⟨s,t,j,g⟩ := pass h
  have m : send 1 ((code u).flatMap (rising (idleAge n+1)))=⟨1,(code u).map lit⟩ :=
    (collected _ _ _).trans (ready _ (legal u))
  simp only [turns]
  rw [stitch (signal (legal u) _) (show send 1 stage0=⟨1,stage1⟩ by rfl) s,
      stitch m (show send 1 stage1=⟨0,stage2⟩ by rfl) t]
  unfold code
  rw [stitch (atZero _) (show send 0 stage2=⟨4,stage3⟩ by rfl) j,
      stitch (atFour _) (show send 2 stage3=⟨3,stage4⟩ by rfl) g]

theorem resumed (u : Tape) (n k : Nat) (z : Tape) :
    turns (pending (code u) (idleAge n) (idleAge n) (delay (idleAge n)+(k+1+1)) z)
      (3*(idleAge n+1)+5)=⟨4,u++timer k z⟩ := by
  rw [turns.add,encounter (legal u)]
  change turn (turns _ 4)=_
  rw [crossed _ _ (lowTimer k z)]
  have g : turn ⟨3,encoded3 u++(stage4++timer (k+1) z)⟩=⟨4,u++([]++timer k z)⟩ :=
    stitch (atThree u) (show send 1 stage4=⟨4,[]⟩ by rfl) (peel (timer k z))
  exact g

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Release.Race.Pending
