import Rule30.PentaTollEastStrikeGridFifoSerialBarrier

/-! An involution on arbitrary binary words. The first 64 bits pass
through. In each subsequent 16-cell block, the fourth bit controls
an XOR on all the others except the second, which is inverted.
A two-bit fragment flips its first bit so a final delimiter can
shield the old data. One- and three-bit fragments pass unchanged. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial.Mask
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 720

inductive State
  | pre (i : Fin 64)
  | fresh
  | one (a : Bool)
  | two (a b : Bool)
  | three (a b c : Bool)
  | rest (d : Bool) (i : Fin 12)

abbrev Code := Sum (Fin 64)
  (Sum (Option (Bool × Option (Bool × Option Bool))) (Bool × Fin 12))

def compact : Small Code :=
  (phase 64).union ((bit.pair (bit.pair saved).optional).optional.union (bit.pair (phase 12)))

def state : State → Code
  | .pre i => .inl i
  | .fresh => .inr (.inl none)
  | .one a => .inr (.inl (some (a,none)))
  | .two a b => .inr (.inl (some (a,some (b,none))))
  | .three a b c => .inr (.inl (some (a,some (b,some c))))
  | .rest d i => .inr (.inr (d,i))

def memory : Small State where
  width := compact.width
  encode q := compact.encode (state q)
  unique := by
    intro x y h
    have e : state x=state y := compact.unique h
    cases x <;> cases y <;> simp_all only [state,reduceCtorEq,Sum.inl.injEq,Sum.inr.injEq,
      Option.some.injEq,Prod.mk.injEq,and_true,State.pre.injEq,State.one.injEq,
      State.two.injEq,State.three.injEq,State.rest.injEq]
    all_goals simp_all

def advance (q : State) (d : Bool) : State := match q with
  | .pre i => if h : 0<i.val then .pre ⟨i.val-1,by omega⟩ else .fresh
  | .fresh => .one d
  | .one a => .two a d
  | .two a b => .three a b d
  | .three _ _ _ => .rest d 11
  | .rest a i => if h : 0<i.val then .rest a ⟨i.val-1,by omega⟩ else .fresh

def send (q : State) (d : Bool) : Word := match q with
  | .pre _ => [d]
  | .three a b c => [a ^^ d,!b,c ^^ d,d]
  | .rest a _ => [d ^^ a]
  | _ => []

def saved : State → Word
  | .one a => [a]
  | .two a b => [a,b]
  | .three a b c => [a,b,c]
  | _ => []

def rewind : State → State
  | .pre i => .pre i
  | .rest a i => .rest a i
  | _ => .fresh

def flush : State → Word
  | .two a b => [!a,b]
  | q => saved q

def machine : Machine := ⟨State,memory,.pre 63,advance,send,flush⟩

def scan (q : State) (w : Word) := machine.sweep q w

theorem nil (q : State) : scan q []=flush q := rfl
theorem cons (q : State) (b : Bool) (w : Word) :
    scan q (b::w)=send q b++scan (advance q b) w := Machine.read _ _ _ _

theorem inverse (q : State) (w : Word) :
    scan (rewind q) (scan q w)=saved q++w := by
  induction w generalizing q with
  | nil =>
    cases q with
    | two a b => cases a <;> rfl
    | _ => rfl
  | cons d w ih =>
    rw [cons]
    have e := ih (advance q d)
    cases q with
    | pre i =>
      change scan (.pre i) (d::scan (advance (.pre i) d) w)=_
      rw [cons]
      unfold advance at e ⊢
      by_cases l : 0<i.val <;> simp only [l,dif_pos,dif_neg,not_false_eq_true] at e ⊢ <;> exact congrArg (List.cons d) e
    | fresh => exact e
    | one a => exact e
    | two a b => exact e
    | three a b c =>
      change scan .fresh ((a ^^ d)::(!b)::(c ^^ d)::d::scan (.rest d 11) w)=_
      rw [cons]
      change scan (.one (a ^^ d)) ((!b)::(c ^^ d)::d::scan (.rest d 11) w)=_
      rw [cons]
      change scan (.two (a ^^ d) (!b)) ((c ^^ d)::d::scan (.rest d 11) w)=_
      rw [cons]
      change scan (.three (a ^^ d) (!b) (c ^^ d)) (d::scan (.rest d 11) w)=_
      rw [cons]
      change [a ^^ d ^^ d,!(!b),c ^^ d ^^ d,d]++scan (.rest d 11) (scan (.rest d 11) w)=_
      change scan (.rest d 11) (scan (.rest d 11) w)=w at e
      rw [e]
      simp [saved]
    | rest a i =>
      change scan (.rest a i) ((d ^^ a)::scan (advance (.rest a i) d) w)=_
      rw [cons]
      have d1 : send (.rest a i) (d ^^ a)=[d] := by simp [send]
      rw [d1]
      unfold advance at e ⊢
      by_cases l : 0<i.val <;> simp only [l,dif_pos,dif_neg,not_false_eq_true] at e ⊢ <;> exact congrArg (List.cons d) e

theorem length (q : State) (w : Word) : (scan q w).length=(saved q).length+w.length := by
  induction w generalizing q with
  | nil => cases q <;> rfl
  | cons b w ih =>
    rw [cons,List.length_append,ih]
    cases q with
    | pre i => by_cases e : 0<i.val <;> simp [advance,saved,send,e,Nat.add_comm]
    | rest a i => by_cases e : 0<i.val <;> simp [advance,saved,send,e,Nat.add_comm]
    | _ => simp [advance,saved,send] <;> omega

theorem undo (w : Word) : machine.step (machine.step w)=w := inverse (.pre 63) _
theorem size (w : Word) : (machine.step w).length=w.length := by
  have u := length (.pre 63) w
  simpa only [saved,List.length_nil,Nat.zero_add] using u

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial.Mask
