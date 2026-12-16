import Rule30.ForwardLoomB75PulseMaps

/-! A sparse driving column determined entirely by a spacing sequence.
Pulse pairs are optional. In either case all installed cells through
site two are independent of the eastern data. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap
open ForwardLoom.B75.Pulse (packet bits nextBit changed change bound)
set_option Elab.async false

structure Plan where
  ask : Nat → Bool
  pair : Bool
  apart : ∀s t,ask s=true → ask t=true → s<t → s+18≤t

namespace Plan

def retry (p : Plan) (t : Nat) :=
  p.pair && decide (8≤t) && p.ask (t-8)

def clock (p : Plan) (t : Nat) := !(p.ask t || p.retry t)

/-- Column index j stands for physical site −j. -/
def west (p : Plan) : Nat → Nat → Bool
  | 0,t => p.clock t
  | 1,t => localRule (p.clock (t+1)) (p.clock t) false
  | j+2,t => localRule (west p (j+1) (t+1)) (west p (j+1) t) (west p j t)

def board (p : Plan) (y : Row) : Row := fun i =>
  if i≤0 then p.west (-i).toNat 0
  else if i<3 then decide (i=2) else y i

def West (p : Plan) (x : Row) (t : Nat) := ∀j : Nat,x (-↑j)=p.west j t

def Idle (x : Row) := x 1=false ∧ x 2=true
def Installed (p : Plan) (x : Row) := p.West x 0 ∧ Idle x

def port (p : Plan) (t : Nat) : Prop :=
  p.ask t=true ∨ ∃s,p.ask s=true ∧ t=s+2

/-- Changes above site five are always allowed. At a primary pulse and
two ticks later all cells from site three eastward are free. -/
structure Follows (p : Plan) (X : Nat → Row) : Prop where
  lower : ∀t i,i≤2 → X (t+1) i=step (X t) i
  near : ∀t, ¬p.port (t+1) → ∀i,i≤5 → X (t+1) i=step (X t) i

variable {p : Plan} {x : Row} {t : Nat}

theorem loaded (p : Plan) (y : Row) : p.Installed (p.board y) := by
  refine ⟨?_,rfl,rfl⟩
  intro j
  rw [board,if_pos (by omega),Int.neg_neg,show (↑j:Int).toNat=j by omega]

theorem east (p : Plan) (y : Row) (i : Int) (l : 3≤i) : p.board y i=y i := by
  rw [board,if_neg (by omega),if_neg (by omega)]

theorem ordinary (p : Plan) (x : Row) : p.Follows (run x) :=
  ⟨fun _ _ _ => rfl,fun _ _ _ _ => rfl⟩

theorem low (h : p.ask t=true) : p.clock t=false := by simp [clock,h]

theorem back {s : Nat} (h : p.retry s=true) :
    ∃t,p.pair=true ∧ p.ask t=true ∧ s=t+8 := by
  simp [retry] at h
  exact ⟨s-8,h.1.1,h.2,by omega⟩

theorem fire : p.clock t=false ↔
    p.ask t=true ∨ ∃s,p.pair=true ∧ p.ask s=true ∧ t=s+8 := by
  simp only [clock,Bool.not_eq_false',Bool.or_eq_true]
  refine or_congr_right ⟨back,?_⟩
  rintro ⟨s,a,b,rfl⟩
  simp [retry,a,b]

theorem West.center (h : p.West x t) : x 0=p.clock t := by
  simpa [west] using h 0

theorem West.next {y : Row} (h : p.West x t) (a : p.clock t=false → x 1=false)
    (e : ∀i,i≤2 → y i=step x i) : p.West y (t+1) := by
  intro j
  rw [e _ (by omega),step]
  cases j with
  | zero =>
    change localRule (x (-↑(1:Nat))) (x 0) (x 1)=p.clock (t+1)
    rw [h 1,h.center,west]
    cases q : p.clock t with
    | false => rw [a q]; cases p.clock (t+1) <;> rfl
    | true => cases x 1 <;> cases p.clock (t+1) <;> rfl
  | succ j =>
    rw [show -↑(j+1:Nat)-1= -↑(j+2:Nat) by omega,
      show -↑(j+1:Nat)+1= -↑j by omega,h,h,h]
    rw [west]
    generalize p.west j t=b, p.west (j+1) t=c, p.west (j+1) (t+1)=d
    cases b <;> cases c <;> cases d <;> rfl

end Plan
end Rule30.DoubleRelay.Bobbin.Track.PulseGap
