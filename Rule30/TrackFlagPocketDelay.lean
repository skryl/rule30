import Rule30.TrackFlagPocketPrefix

/-! Three delayed bits take seven extra states in total. Just
after a detection the marker has a known state, and cannot fire
during the following three samples. This works on any bit stream. -/
namespace Rule30.TrackPairRead.Pocket
open Single.Reader (State transition)
set_option Elab.async false
set_option maxHeartbeats 1500000

inductive Delay where
  | watch (s : State)
  | heard
  | wait (a : Bool)
  | forRead (a b : Bool)

open Delay

def next : Delay → Bool → Delay
  | watch s,b => if (transition s b).2 then heard else watch (transition s b).1
  | heard,b => wait b
  | wait a,b => forRead a b
  | forRead a b,c =>
    watch (transition (transition (transition (.live 2) a).1 b).1 c).1

def marker : Delay → State
  | watch s => s
  | heard => .live 2
  | wait a => (transition (.live 2) a).1
  | forRead a b => (transition (transition (.live 2) a).1 b).1

def first : Delay → Bool
  | heard => true
  | _ => false

def second : Delay → Bool
  | wait _ => true
  | _ => false

def third : Delay → Bool
  | forRead _ _ => true
  | _ => false

theorem restart {s : State} {b : Bool} (h : (transition s b).2=true) :
    (transition s b).1=.live 2 := by
  cases s with
  | cold _ | live _ => cases b <;> contradiction
  | pending r => cases r <;> cases b <;> first | rfl | contradiction

theorem timing (s : Delay) (b : Bool) :
    marker (next s b)=(transition (marker s) b).1 ∧
    first (next s b)=(transition (marker s) b).2 ∧
    second (next s b)=first s ∧ third (next s b)=second s := by
  cases s with
  | watch v =>
    cases h : (transition v b).2
    · simp [marker,next,first,second,third,h]
    simp [marker,next,first,second,third,h,restart h]
  | heard => cases b <;> decide
  | wait a => cases a <;> cases b <;> decide
  | forRead a c => cases a <;> cases c <;> cases b <;> decide

def code : Delay → Fin 46
  | watch s => ⟨(Solo.frontCode s).val,by omega⟩
  | heard => 39
  | wait a => ⟨40+a.toNat,by cases a <;> decide⟩
  | forRead a b => ⟨42+2*a.toNat+b.toNat,by cases a <;> cases b <;> decide⟩

theorem unique {s t : Delay} (h : code s=code t) : s=t := by
  have x := congrArg Fin.val h
  cases s <;> cases t <;> simp only [code] at x
  all_goals first | rfl | omega | skip
  case wait.forRead a _ _ => cases a <;> simp at x <;> omega
  case forRead.wait _ _ a => cases a <;> simp at x <;> omega
  case watch.watch a b => exact congrArg watch (Solo.frontUnique (Fin.ext x))
  case wait.wait a b => cases a <;> cases b <;> first | rfl | contradiction
  case forRead.forRead a b c d =>
    cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | contradiction

end Rule30.TrackPairRead.Pocket
