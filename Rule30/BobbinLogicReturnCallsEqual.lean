import Rule30.BobbinLogicReturnCallsPlan

/-! Two programs compare arbitrary finite bit strings. Neither
installation depends on the length or contents of the other. A
mismatch stops both programs immediately, preserving the tails. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Equal
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

def ask : Call := ⟨false,false⟩

def left : Word → Plan
  | [] => .ask (fun _ => none) (fun _ => .done)
  | a::u => .ask (fun _ => some ⟨true,a⟩) (fun _ => left u)

def right : Word → Plan
  | [] => .done
  | a::u => .ask (fun b => if a=b then some ask else none) (fun _ => right u)

def start (u v : Word) : Config Plan Plan :=
  ⟨true,some ask,left u,right v⟩

def tape (u v : Word) := literal west east (start u v)

def time : Word → Word → Nat
  | [],_ => 10
  | _::_,[] => 18
  | a::u,b::v => if b=a then 18+time u v else 18

def finish : Word → Word → Config Plan Plan
  | [],v => ⟨false,none,.done,right v⟩
  | _::u,[] => ⟨true,none,left u,.done⟩
  | a::u,b::v => if b=a then finish u v else ⟨true,none,left u,right v⟩

theorem ends (u v : Word) :
    (finish u v).call=none ∧ (success west east (finish u v) ↔ u=v) := by
  have l (x : Word) : left x≠.done := by cases x <;> simp [left]
  have r (x : Word) : right x=.done ↔ []=x := by cases x <;> simp [right]
  induction u generalizing v with
  | nil => simp [Calls.ends,finish,r]
  | cons a u ih =>
    cases v with
    | nil => simp [Calls.ends,finish,l]
    | cons b v =>
      rw [finish]
      by_cases h : b=a
      · subst b
        simpa using ih v
      simp [Calls.ends,h,l,Ne.symm h]

theorem compare (u v : Word) :
    turns (loaded west east (start u v)) (time u v)=loaded west east (finish u v) := by
  induction u generalizing v with
  | nil => exact one west east (start [] v)
  | cons a u ih =>
    let s := start (a::u) v
    have e : turns (loaded west east s) 18 =
        loaded west east (step west east (step west east s)) := by
      rw [show 18=ticks s+ticks (step west east s) by cases a <;> rfl,turns.add,one,one]
    cases v with
    | nil => exact e
    | cons b v =>
      rw [time,finish]
      by_cases h : b=a
      · rw [if_pos h,if_pos h,turns.add,e]
        have y : step west east (step west east (start (a::u) (b::v)))=start u v := by
          change Config.mk true (if b=a then some ask else none) (left u) (right v)=_
          rw [if_pos h]
          rfl
        rw [y]
        exact ih v
      rw [if_neg h,if_neg h,e]
      have y : step west east (step west east (start (a::u) (b::v)))=
          ⟨true,none,left u,right v⟩ := by
        change Config.mk true (if b=a then some ask else none) (left u) (right v)=_
        rw [if_neg h]
      rw [y]

theorem binary (u v : Word) :
    let w := tape u v
    Fifo.read w (stamp w (time u v))=loaded west east (finish u v) := by
  dsimp only
  rw [Fifo.exact,tape,installed,compare]

theorem correct (u v : Word) :
    (∃t,line source (tape u v) t=[]) ↔ u=v := by
  rw [Fifo.halt,tape,installed,Depth.drop _ (time u v),compare,
    silent _ _ (ends u v).1,(ends u v).2]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Equal
