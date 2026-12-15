import Rule30.CompassQueueFlareCascadeDockAlarm

/-! Recognize the scheduled family by syntax alone. No comparison
with a marked source configuration is used in this choice.
A 66-cell extension of the patch unifies the left exteriors. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Cascade.Docked
open Pulse (Word)
open CTS (initial next)
open ForwardLoom.Switch.Cascade (program target)
open Prefix (alarm)

def unpack : Word → Word
  | a::_::_::v => a::unpack v
  | _ => []

def args (w : Word) := unpack (w.drop 3)
def digit (w : Word) := w[1]?.getD false
def member (w : Word) := 2≤weight (args w) ∧ input (args w) (digit w)=w
instance (w : Word) : Decidable (member w) := by unfold member;infer_instance

theorem unpacked (u : Word) : unpack (slots u)=u := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [slots,unpack,ih]

theorem recovered (u : Word) (b : Bool) : args (input u b)=u := unpacked u

theorem admitted (u : Word) (b : Bool) (h : 2≤weight u) : member (input u b) := by
  rw [member,recovered]
  exact ⟨h,rfl⟩

theorem neutral (a b c : Bool) (v : Word) :
    member (a::b::c::v) ↔ member (a::false::c::v) := by
  simp [member,input,digit,args]

def rawCode := Dock.code target (fun w => index (args w))
  (fun w => count (args w) (digit w))

def western : Period where
  bits := List.ofFn fun i : Fin 143 => bit (123-↑i.val)
  positive := by rw [List.length_ofFn];decide

def ready : Encoding where
  left := western
  right := Watched.code.right
  start w := rawCode.start w-66
  data w := List.ofFn fun i : Fin ((rawCode.data w).length+66) =>
    rawCode.row w (rawCode.start w-66+↑i.val)

theorem padded (w : Word) : ready.row w=rawCode.row w := by
  funext i
  rw [Encoding.row]
  dsimp only [ready]
  split
  · rename_i h
    rw [Encoding.row,if_pos (by omega : i<rawCode.start w),
      show rawCode.left=Rounds.left from rfl]
    simp only [western,Rounds.left,Period.read,List.get_eq_getElem,List.getElem_ofFn,
      List.length_ofFn]
    exact same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show rawCode.start w-66+↑(i-(rawCode.start w-66)).toNat=i by omega]
  rename_i h
  rw [List.length_ofFn] at h
  rw [Encoding.row,if_neg (by omega : ¬i<rawCode.start w),
    dif_neg (by omega : ¬(i-rawCode.start w).toNat<(rawCode.data w).length),
    show rawCode.right=Watched.code.right from rfl]
  have blank (j : Nat) : Watched.code.right.read j=false := by simp [Watched.code,Period.read]
  rw [blank,blank]

def select (w : Word) := if member w then ready else Cascade.machine

def encoding : Encoding where
  left := western
  right := Watched.code.right
  start w := (select w).start w
  data w := (select w).data w

theorem selected (w : Word) : encoding.row w=(select w).row w := by
  funext i
  rw [Encoding.row,Encoding.row]
  dsimp only [encoding]
  rw [select]
  split <;> rfl

theorem normal (u : Word) (b : Bool) (h : 2≤weight u) :
    encoding.row (input u b)=board u b := by
  rw [selected,select,if_pos (admitted u b h),padded,rawCode,Dock.placed,recovered]
  rfl

theorem fallback (w : Word) (h : ¬member w) : encoding.row w=Cascade.machine.row w := by
  rw [selected,select,if_neg h]

def reading (w : Word) := if member w then reader (args w) (digit w) else Cascade.stream w

theorem installed (u : Word) (b : Bool) (h : 2≤weight u) :
    reading (input u b)=reader u b := by
  rw [reading,if_pos (admitted u b h),recovered]
  rfl

theorem covered (w : Word) : ∃ r : Couple.Answer target,
    r.w=w ∧ r.clock=reading w ∧ r.clock.x=encoding.row w := by
  by_cases a : member w
  · obtain ⟨u,b,h,rfl⟩ : ∃ u b,2≤weight u ∧ input u b=w :=
      ⟨_,_,a.1,a.2⟩
    exact ⟨answer u b h,rfl,(installed u b h).symm,(normal u b h).symm⟩
  rw [reading,if_neg a,fallback w a]
  exact ⟨Cascade.answer w,rfl,rfl,Cascade.installed w⟩

theorem init (w : Word) :
    Cascade.simulation.Rel (initial program w) (encoding.row w) := by
  obtain ⟨s,a,_,b⟩ := covered w
  rw [←b,←a]
  exact s.initRel

theorem correct (w : Word) :
    Halts next target.marked (initial program w) ↔ alarm.eventually (encoding.row w) :=
  Cascade.simulation.correct (init w)

theorem observer (w : Word) :
    (reading w).x=encoding.row w ∧ (reading w).Loaded program ∧
    (alarm.eventually (encoding.row w) ↔ ∃ i,(reading w).RawReport [3,1,0] 2 i 0) := by
  obtain ⟨s,a,d,b⟩ := covered w
  rw [←d,←correct,←a]
  rw [←a] at b
  exact ⟨b,s.loaded,s.clock.rawObserver (p:=target) s.loaded s.launched⟩

theorem empty : ∀ t,¬alarm.fires (run (encoding.row []) t) :=
  fun t g => vacant 0 ((correct []).mpr ⟨t,g⟩)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Cascade.Docked
