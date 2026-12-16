import Rule30.WatchHeadCanalUnisonDates

import Rule30.ForwardLoomBobbinBits

/-! Bobbin's five instructions occupy 21 physical cells.
The fixed right header returns every 256 ticks. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Unison
open Compass.Pulse (Word)
open Fast (Clock Top)
open Ruler (frame)
set_option maxRecDepth 7000
abbrev bobbin := ForwardLoom.Bobbin.source
abbrev input := ForwardLoom.Bobbin.Fifo.load

def seed : Row := fun i => if i<0 then false else (0x181103:Nat).testBit i.toNat

theorem edge : Center.Edge seed 0 :=
  ⟨by decide,fun i h => by simp [seed,h]⟩

theorem compact : Top seed 0 0x181103 := by
  intro i
  rw [seed,if_neg (by omega),Int.zero_add]
  rfl

theorem returns : ∀i≥0,frame seed 256 i=seed i :=
  compact.returns (k:=0) (by decide +kernel)

theorem fresh (t : Nat) (l : 0<t) :
    frame (frame seed 1) t (0-↑(2*(1+t):Nat))≠
      frame seed 1 (0-↑(2*(1+t):Nat)) := by
  rw [←Ruler.add,frame,frame,
    show (0:Int)-↑(2*(1+t):Nat)+↑(1+t:Nat)=0-↑(1+t:Nat) by omega,
    (edge.after (1+t)).1,(edge.after 1).2 _ (by omega)]
  decide

def origin : Clock where
  x := frame seed 1
  P := 256
  d := 0
  E := 0
  B k := 2*(1+256*2^k)
  H i h := by
    rw [←Ruler.add,Nat.add_comm,Ruler.add]
    exact Ruler.same returns 1 _ h
  L k := fresh _ (Nat.mul_pos (by decide) (Nat.two_pow_pos _))

theorem loaded : origin.Loaded bobbin := by
  have h : origin.table 21 origin.x=List.ofFn fun i : Fin 21 => seed (0+1+↑i.val) := by
    unfold Clock.table
    apply congrArg List.ofFn
    funext i
    rw [show origin.d=0 from rfl,show origin.P-1=255 from rfl,show origin.x=frame seed 1 from rfl,
      ←Ruler.add,show 1+255=256 by decide]
    rw [returns _ (by omega)]
  apply Eq.trans h
  decide +kernel

theorem limitTable : (limit origin).Loaded bobbin := by
  apply Eq.trans _ loaded
  unfold Clock.table
  apply congrArg List.ofFn
  funext i
  exact Ruler.same (high origin) _ (origin.d+1+↑i.val) (by omega)

variable (w : Word) (n : Nat)

def board := start w (finite origin n)
def full := start w (limit origin)
def delay := 1+256*(offset origin n+Queue.launch 0 w)

theorem birth (q : Clock) :
    (start w (finite q n)).x=q.row (offset q n+Queue.launch 0 w) :=
  Flare.Focus.aged q _ _

theorem born : (board w n).x=frame seed (delay w n) := by
  rw [board,birth,Clock.row,delay,Ruler.add,
    show origin.P=256 from rfl,show origin.x=frame seed 1 from rfl]

theorem table : (board w n).Loaded bobbin :=
  Flare.Focus.agedLoaded _ _ (Flare.Focus.agedLoaded _ _ loaded)

theorem completeTable : (full w).Loaded bobbin :=
  Flare.Focus.agedLoaded _ _ limitTable

theorem dates (k : Nat) : Flare.Focus.Path.elapsed bobbin w k=elapsed bobbin w k :=
  rfl

theorem width :
    let x := (board w n).x
    (∀i< -↑(2*delay w n:Nat),x i=false) ∧ (∀i>20,x i=false) := by
  dsimp only
  rw [born]
  generalize delay w n=t
  constructor
  · intro i h
    rw [frame]
    apply (edge.after t).2
    omega
  have g : ∀i>20,seed i=false := by
    intro i h
    rw [seed,if_neg (by omega),Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le (show 0x181103<2^21 by decide)
        (Nat.pow_le_pow_right (by decide) (by omega)))]
  intro i h
  exact (Compass.Pulse.dark g t).2 i h

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Unison
