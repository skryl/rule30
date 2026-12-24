import Rule30.BobbinRelayRailTwinStageTurnGatedBundleStream
import Rule30.BobbinRelayRailTwinBoot
import Rule30.BobbinRelayRailTwinSample

/-!
The first 22 trits of the turn marker are available after any one
of the five two-register records. The front accepts a full pulse train.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Stream
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

abbrev Order := Fin 5
abbrev Script := Nat → Order
abbrev Registers := Nat × Nat
def alpha (i : Order) := if i=0 then 117 else if i=1 then 119 else 118
def load (f : Script) : Tape := fun i => Twin.word (f (i/2619)) (i%2619)
def total (d : Order → Nat) (f : Script) : Nat → Nat
  | 0 => 0
  | j+1 => total d f j+d (f j)

def executes (op : Order) (s t : Registers) : Prop :=
  match op.val with
  | 0 => s=(t.1+1,t.2)
  | 1 => t=(s.1+1,s.2)
  | 2 => t=s
  | 3 => s=(t.1,t.2+1)
  | _ => t=(s.1,s.2+1)

theorem transferCounts {s t : Registers} {op : Order} (h : executes op s t) :
    s.1+alpha op=t.1+118 ∧ s.2+Twin.delta op=t.2+21 := by
  have a : ∀i : Order,i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide
  rcases s with ⟨p,q⟩
  rcases t with ⟨r,b⟩
  rcases a op with rfl|rfl|rfl|rfl|rfl <;>
    simp [executes,alpha,Twin.delta] at * <;> omega

theorem bound (f : Script) (k : Nat) : total Twin.delta f k≤22*k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [total]
    have l : Twin.delta (f k)≤22 := (by decide : ∀ i : Fin 5,Twin.delta i≤22) _
    omega

theorem steadyFrom {w : Nat} {s : Forward.Track}
    (h : Forward.inspect pulse [cold] s w 0 pulse [cold]=true)
    (l : Forward.length s=2619)
    (t : Repeat.manyBits pulse w%2^2619=w%2^2619) :
    Steady pulse pulse w 2619 := by
  obtain ⟨a,c,d⟩ := Twin.boot w.testBit
  have u := (Short.extra a).1
  have v : Window (Twin.start w.testBit) 26 (Forward.length s) w.testBit :=
    fun i _ => congrFun d i
  have y := Forward.advance (k:=0) (by decide) h (ahead.mpr ⟨u,⟨rfl,c⟩⟩) v
  apply steady _ t
  rw [←l]
  exact (v.sweep u).symm.trans y.incoming

def ReadyRecord (i : Order) :=
  ∀{x : Tape} {n a b : Nat},2≤n → Ahead x n a → At x n (Short.line (b+1)) →
    Window x n 2619 (Twin.word i) →
    Ahead x (n+2619) (a+alpha i) ∧ At x (n+2619) (train pulse endMark (b+1+Twin.delta i))

theorem checkedRecord {i : Order} {s : Forward.Track}
    (h : Forward.inspect pulse [cold] s (Twin.bits i) 0 pulse [cold]=true)
    (l : Forward.length s=2619) (g : Forward.gain s=15*alpha i)
    (t : Repeat.manyBits pulse (Twin.bits i)%2^2619=Twin.bits i%2^2619)
    (e : Checked (image Short.mark) (train pulse endMark (Twin.delta i)) (Twin.bits i) 2619) :
    ReadyRecord i := by
  intro x n a b hn p v w
  refine ⟨run_path hn h l g (Short.extra v).1 p w,?_⟩
  rw [←Twin.regular] at v
  exact certifiedTrain (steadyFrom h l t) e v w

theorem regularEnd {x : Tape} {n b : Nat} (h : At x n (train pulse endMark b)) :
    At x n (Short.line b) := by
  induction b generalizing x with
  | zero => exact (At.take (a:=Short.mark) (b:=endMark.drop 14) h).1
  | succ b ih =>
    obtain ⟨q,t⟩ := At.take (a:=pulse) (b:=train pulse endMark b) h
    exact q.extend (ih t)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Stream
