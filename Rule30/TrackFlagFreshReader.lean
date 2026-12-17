import Rule30.TrackFlagFreshAcquire

/-! The receiver is initialized with an empty counter and a cold
marker. It gets only one observed bit per ordinary tick. No part
of the verifier needs r, the tick or the current packet phase. -/
namespace Rule30.TrackPairRead.Fresh
open Rotor.Front.Pair.Compass
open Pulse (Word)
open TrackFlag.Walk (epoch)
open TrackFlag.Walk.Feed (date)
open Solo (view Stamp finish)
open Pocket (Delay)
set_option Elab.async false
set_option maxHeartbeats 1900000

variable {p : CTS.Program} {A : Type}

structure Reader (A : Type) where
  delay : Delay
  gate : Gate A

def start (A : Type) : Reader A := ⟨.watch (.cold 0),.wait 0⟩

def step (c : Engine p A) (s : Reader A) (b : Bool) : Reader A × Bool :=
  let d := if Pocket.third s.delay then update c s.gate b else (s.gate,false)
  (⟨Pocket.next s.delay b,d.1⟩,d.2)

def state (c : Engine p A) (f : Nat → Bool) : Nat → Reader A
  | 0 => start A
  | t+1 => (step c (state c f t) (f t)).1

def hit (c : Engine p A) (f : Nat → Bool) (t : Nat) :=
  (step c (state c f t) (f t)).2

theorem same (c : Engine p A) (f : Nat → Bool) (t : Nat) :
    let y := (state c f t).delay
    let x := Solo.state p f t
    Pocket.marker y=x.front ∧ Pocket.first y=x.first ∧ Pocket.second y=x.second ∧
      Pocket.third y=x.third := by
  dsimp only
  induction t with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | succ t ih =>
    obtain ⟨a,b,d,_⟩ := ih
    obtain ⟨u,v,h,k⟩ := Pocket.timing (state c f t).delay (f t)
    rw [a] at u v
    exact ⟨u,v,h.trans b,k.trans d⟩

theorem wants (c : Engine p A) (a : Stamp p) (w : Word) (r t : Nat) :
    let f := fromTick (view p ((Queue.code p).row w)) r
    Pocket.third (state c f t).delay=true ↔
    ∃e,heard p w r e ∧ r+t=finish p e+6 := by
  dsimp only
  rw [(same c _ t).2.2.2]
  by_cases h : 3≤t
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_comm 3 u,Solo.delayed,detected a]
    constructor
    · rintro ⟨e,g,m,l⟩
      exact ⟨e,⟨g,m⟩,by omega⟩
    rintro ⟨e,⟨g,m⟩,l⟩
    exact ⟨e,g,m,by omega⟩
  constructor
  · intro y
    rcases (show t=0 ∨ t=1 ∨ t=2 by omega) with b|b|b <;> subst t <;> contradiction
  rintro ⟨e,⟨_,m⟩,l⟩
  have : date p e≤finish p e := Nat.le_add_right ..
  omega

theorem localStep (c : Engine p A) (a : Stamp p) (w : Word) (r t : Nat) :
    let f := fromTick (view p ((Queue.code p).row w)) r
    let s := (state c f t).gate
    let e := epoch p (r+t)
    ((state c f (t+1)).gate,hit c f t)=
    if r+t=finish p e+6 then receive c w r e s else (s,false) := by
  let f := fromTick (view p ((Queue.code p).row w)) r
  dsimp only
  rw [state,hit,step]
  dsimp only
  by_cases g : Pocket.third (state c f t).delay=true
  · obtain ⟨i,d,u⟩ := (wants c a w r t).mp g
    rw [if_pos g]
    change ((update c _ (view p _ (r+t))).1,(update c _ (view p _ (r+t))).2)=_
    rw [u,Solo.appointed,if_pos rfl,receive,if_pos d,Solo.payload a.1 d.1.1 d.1.2]
  rw [if_neg g]
  split
  · rename_i k
    have y : ¬heard p w r (epoch p (r+t)) :=
      fun h => g ((wants c a w r t).mpr ⟨_,h,k⟩)
    rw [receive,if_neg y]
  rfl

end Rule30.TrackPairRead.Fresh
