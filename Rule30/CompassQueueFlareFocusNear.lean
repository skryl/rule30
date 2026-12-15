import Rule30.CompassQueueFlareFocusCode
import Rule30.CompassQueueFlareNorResult

/-! A concrete raw origin. On any tape, test the first promoted
head including a promotion after a zero. This suffices for the
whole halting question on every input of length at most three. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Focus.Near
open Pulse (Word)
open CTS (next Config halted)
open Nor (program)
open Prefix (alarm)

def seed := Nor.clock 0 []

theorem period : seed.P=2^1 := rfl

theorem loaded : seed.Loaded program := Nor.loaded ..

theorem origin : Focus.origin seed 42 :=
  ⟨by decide,fun i l => Nor.blank 0 [] i (by unfold site;omega)⟩

def limit (w : Word) := min 1 w.length
def code := Focus.code seed program 42 limit

theorem installed (b : Bool) (w : Word) :
    code.row (b::w)=test seed program [b] w :=
  compiled seed program 42 origin limit [b] w (by simp [limit])

theorem comparator (w : Word) :
    rings (code.row w) ↔ Nor.target.marked (next (Nor.start w)) := by
  cases w with
  | nil =>
    rw [code,encoded seed program 42 origin,verdict]
    constructor
    · intro e;cases e
    intro h
    have g : (0:Nat)=1 := congrArg Fin.val h.1
    omega
  | cons b w =>
    rw [installed]
    exact source seed [b] w (d:=Nor.target) (by cases b <;> decide)

theorem safe (w : Word) (e : ¬Halts next Nor.target.marked (Nor.start w)) :
    ¬rings (code.row w) :=
  fun h => e ⟨1,(comparator w).mp h⟩

theorem output (b : Bool) (w : Word) (e : w.head?=some true) :
    first (code.row (b::w)) (if b then 733 else 1569) := by
  have s : batch program 0 [b]=[] := by cases b <;> rfl
  have g : tick seed program [b] w.length=if b then 2 else 6 := by
    rw [tick,period,duration,s,body,Nat.mul_zero,Nat.add_zero]
    cases b <;> rfl
  rw [installed,show (if b then 733 else 1569)=315+209*tick seed program [b] w.length
    by rw [g];cases b <;> decide]
  exact arrive _ _ _ _ (by rw [s,List.append_nil,e])

theorem exchange (b : Bool) (w : Word) :
    let t := if b then 2 else 6
    let a := Key.tap (station t)
    Copy.flip (run (code.row (b::false::w)) t) a=run (code.row (b::true::w)) t := by
  have s : batch program 0 [b]=[] := by cases b <;> rfl
  have g : tick seed program [b] (w.length+1)=if b then 2 else 6 := by
    rw [tick,period,duration,s,body,Nat.mul_zero,Nat.add_zero]
    cases b <;> rfl
  dsimp only
  rw [installed,installed,←g]
  exact single ..

private def quiet (s : Config program) :=
  halted s ∨ s=⟨⟨1,by decide⟩,[false]⟩ ∨ s=⟨⟨1,by decide⟩,[false,false]⟩ ∨ s=⟨⟨1,by decide⟩,[false,true]⟩ ∨
    s=⟨⟨2,by decide⟩,[false]⟩ ∨ s=⟨⟨2,by decide⟩,[true]⟩ ∨ s=⟨⟨3,by decide⟩,Nor.out⟩ ∨ s=Nor.start [true,false,true]

private theorem closed {s : Config program} (a : quiet s) :
    ¬Nor.target.marked s ∧ quiet (next s) := by
  rcases a with e|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [show next s=s by rw [next,e]]
    exact ⟨Queue.silent (p:=Nor.target) e 0,.inl e⟩
  all_goals
    constructor
    · simp only [Plan.Target.marked];decide
    unfold quiet
    repeat' first | exact Or.inl rfl | exact rfl | apply Or.inr

private theorem entry (w : Word) (l : w.length≤3)
    (g : ¬Nor.target.marked (next (Nor.start w))) : quiet (next (Nor.start w)) := by
  match w with
  | [] => exact .inl rfl
  | [b] => cases b <;> exact .inl rfl
  | [b,false] => cases b <;> exact .inr (.inl rfl)
  | [b,false,false] => cases b <;> exact .inr (.inr (.inl rfl))
  | [b,false,true] => cases b <;> exact .inr (.inr (.inr (.inl rfl)))
  | b::true::v => cases b <;> exact False.elim (g ⟨rfl,rfl⟩)
  | _::false::_::_::_ => simp at l

theorem correct (w : Word) (l : w.length≤3) :
    Halts next Nor.target.marked (Nor.start w) ↔ alarm.eventually (code.row w) := by
  rw [Prefix.hears,comparator]
  constructor
  · rintro ⟨u,g⟩
    apply Classical.byContradiction
    intro a
    cases u with
    | zero =>
      have f : (0:Nat)=1 := congrArg Fin.val g.1
      omega
    | succ u =>
      have h : quiet (Nor.atStep w (u+1)) := by
        clear g
        induction u with
        | zero => exact entry w l a
        | succ i ih =>
          rw [Nor.atStep,Nor.oneMore]
          exact (closed ih).2
      exact (closed h).1 g
  exact fun g => ⟨1,g⟩

theorem missed :
    Halts next Nor.target.marked (Nor.start [true,false,true,false]) ∧
      ¬rings (code.row [true,false,true,false]) := by
  rw [comparator]
  refine ⟨⟨5,rfl,rfl⟩,?_⟩
  intro g
  have e : some false=some true := g.2
  contradiction

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Focus.Near
