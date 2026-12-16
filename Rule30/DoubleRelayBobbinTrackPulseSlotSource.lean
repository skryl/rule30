import Rule30.DoubleRelayBobbinTrackPulseSlotCommand

/-! The compiler takes the actual six-bit tape. The receiver does
not need its length, the selected index, or the command number. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap.Slot.Source
set_option Elab.async false

def unpack : Word → Word
  | a::b::_::_::_::_::w => a::b::unpack w
  | _ => []

theorem parse (w : List Pair) : unpack (input w)=flat w := by
  induction w with
  | nil => rfl
  | cons q w ih =>
    change q.1::q.2::unpack (input w)=q.1::q.2::flat w
    rw [ih]

def encoding : Encoding := { code with
  start := fun v => code.start (unpack v)
  data := fun v => code.data (unpack v) }

theorem literal (w : List Pair) : encoding.row (input w)=row w := by
  change code.row (unpack (input w))=_
  rw [parse]
  rfl

theorem placed (u : List Pair) (q : Pair) (v : List Pair) :
    stock (u++q::v) u.length=some q := by
  rw [stock,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  rfl

theorem incoming (u : List Pair) (q : Pair) (v : List Pair) :
    let x := encoding.row (input (u++q::v))
    run x (500*u.length+428) 0=q.1 ∧ run x (500*u.length+451) 3=q.1 ∧
    run x (500*u.length+452) 2=q.1 ∧ run x (500*u.length+467) 0=q.2 := by
  rw [literal]
  have a := placed u q v
  have g := installed (u++q::v)
  have e := delivery g (fun _ => none) a
  dsimp only at e
  rw [ordinary] at e
  have h := (Plan.ordinary _ _).actual g
  have s := (h (start u.length+18)).center.trans (clock a (by decide))
  have t := (h (start u.length+57)).center.trans (clock a (by decide))
  have j : signal q 18=q.1 := by rcases q with ⟨b,c⟩;cases b <;> cases c <;> rfl
  have k : signal q 57=q.2 := by rcases q with ⟨b,c⟩;cases b <;> cases c <;> rfl
  exact ⟨s.trans j,e.2.1,e.2.2,t.trans k⟩

theorem reports (u : List Pair) (a : Bool) (v : List Pair) :
    let t := input (u++(a,true)::v)
    detector.fires (run (encoding.row t) (500*u.length+496)) ↔
      (after t (rank u a v+1)).tape=pending u a v ++ blank := by
  dsimp only
  rw [literal,exactDates,appendant,List.append_cancel_left_eq]
  constructor
  · rintro ⟨i,h,e⟩
    have s : i=u.length := by omega
    subst i
    change stock _ _=_ at h
    rw [placed] at h
    cases a <;> first | contradiction | rfl
  intro z
  cases a
  · contradiction
  exact ⟨_,placed u (true,true) v,rfl⟩

theorem unique (u : Word) (a : Bool) (v : Word) (i : Nat) (b : Bool) :
    (select u a v)[i]?=some (b,true) ↔ i=u.length ∧ a=b := by
  unfold select
  have e : (low u).length=u.length := by simp [low]
  by_cases l : i<(low u).length
  · rw [List.getElem?_append_left l]
    exact iff_of_false (fun h => noChoice u _ (List.mem_of_getElem? h)) (by omega)
  rw [List.getElem?_append_right (by omega)]
  by_cases p : i=(low u).length
  · rw [p,Nat.sub_self,e]
    simp
  obtain ⟨j,b⟩ : ∃j,i-(low u).length=j+1 := ⟨i-(low u).length-1,by omega⟩
  rw [b,List.getElem?_cons_succ]
  exact iff_of_false (fun h => noChoice v _ (List.mem_of_getElem? h)) (by omega)

end Rule30.DoubleRelay.Bobbin.Track.PulseGap.Slot.Source
