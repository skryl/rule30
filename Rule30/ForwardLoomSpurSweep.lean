import Rule30.ForwardLoomSpur

/-! Each nonempty X sweep gives one count or one test. The
following generated Y sweep rearms the run detector, regardless of
the contents of the new word or the number of intervening Z blocks. -/
namespace Rule30.ForwardLoom.Spur
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Weave
open HiddenTile.Ivy.Fifo (Word)
open Code (shift)
set_option Elab.async false

variable (t : Fin 4) (c : Table)

def x (p : Bool) : Pulse := if p then .x1 else .x0

theorem twice (r : Meter) (k : Pulse) : tick t (tick t r k) k=tick t r k := by
  cases r with
  | none => simp only [latched]
  | some z =>
    rcases z with ⟨i,b⟩
    cases b <;> cases k <;> simp [tick]
    split <;> rfl

theorem letter_read (p a : Bool) (r : Meter) :
    feed (p:=program c) t (slot p) r (letter a)=tick t r (x p) := by
  cases p <;> cases a <;> simp only [letter,feed,mark,shift, show (program c).size=8 by rfl, show (slot true).val=4 by decide, show (slot false).val=0 by decide] <;> rfl

theorem record_read (q b : Bool) (r : Meter) :
    feed (p:=program c) t (slot q) r (record (some b))=tick t r .y := by
  cases q <;> cases b <;> simp only [record,feed,mark,shift, show (program c).size=8 by rfl, show (slot true).val=4 by decide, show (slot false).val=0 by decide] <;> rfl

theorem input_read (p : Bool) (w : Word) (ne : w≠[]) (r : Meter) :
    feed (p:=program c) t (slot p) r (input w)=tick t r (x p) := by
  induction w generalizing r with
  | nil => contradiction
  | cons a w ih =>
    rw [input,List.flatMap_cons,←input,feed_append,letter_read,
      show (letter a).length=8*1 by cases a <;> rfl,fixed]
    by_cases e : w=[]
    · rw [e];rfl
    rw [ih e,twice]

theorem middle_read (q : Bool) (s : Script) (r : Meter) :
    feed (p:=program c) t (slot q) r (middle s)=
    if s.any Option.isSome then tick t r .y else r := by
  induction s generalizing q r with
  | nil => rfl
  | cons a s ih =>
    rw [middle,List.flatMap_cons,←middle,feed_append]
    cases a with
    | none =>
      rw [show shift (p:=program c) (slot q) (record none).length=slot (!q) by
            apply Fin.ext;change ((slot q).val+4)%8=(slot (!q)).val;cases q <;> decide]
      exact ih _ _
    | some b =>
      rw [record_read,show (record (some b)).length=8*1 by cases b <;> rfl,fixed,ih,twice]
      simp

theorem emitted (P : Word) (hp : P≠[]) (p : Bool) (w : Word) (hw : w≠[]) :
    (stream (Track.machine P).compile (p,w)).any Option.isSome=true := by
  obtain ⟨a,v,rfl⟩ := List.exists_cons_of_ne_nil hw
  obtain ⟨b,u,rfl⟩ := List.exists_cons_of_ne_nil hp
  cases p <;> cases a <;> rfl

theorem read_round (P : Word) (hp : P≠[]) (s : State) (h : s.2≠[]) (r : Meter) :
    listen t (start (Track.machine P).compile s) r (cost (Track.machine P).compile s)=
    tick t (tick t r (x s.1)) .y := by
  rw [cost,plus,middleAt]
  have l : 8*s.2.length=(start (Track.machine P).compile s).tape.length :=
    (Weave.length _).symm
  rw [l,sweep]
  change listen t (pivot _ _ _) (feed (p:=program (Track.machine P).compile) t
    (slot s.1) r (input s.2)) _=_
  rw [input_read _ _ _ _ h]
  refine (sweep t (pivot (Track.machine P).compile s.1 (stream (Track.machine P).compile s)) _).trans ?_
  change feed (p:=program (Track.machine P).compile) t (slot s.1) _
    (middle (stream (Track.machine P).compile s))=_
  rw [middle_read,emitted P hp s.1 s.2 h]
  rfl

end Rule30.ForwardLoom.Spur
