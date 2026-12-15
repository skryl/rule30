import Rule30.CompassQueueFlareRejoin

/-! All inputs with a fixed three-symbol prefix and suffix length
share the same timing and same target location. The two histories
of interest arrive at one location at different times. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Rejoin
open Pulse (Word)
open Fast (Top)
open Prefix (alarm)
open Ruler (frame)

variable (w : Word) (m : Nat)

def station := 26061+m+2*(ticks w-39090)
def pin := Key.tap (station w m)
def pos := pin w m-↑(ticks w)
def incoming : Row := fun i => (upper w).testBit (i-pos w m).toNat
def board := Key.load (incoming w m) (ticks w) (station w m) true

theorem place (b : Bool) : station (input b) m=26061+m := by
  rw [station,time]
  split <;> omega

theorem opening :
    Key.Open (run (board w m) (ticks w)) (station w m) true := Key.opens ..

theorem enough : 26*↑(ticks w)+50≤3*Key.address (station w m) := by
  unfold Key.address gate station
  omega

def start := 2-((37+(2-Key.address (station w m))-39*↑(ticks w)-47)%143)

theorem plate :
    Base (board w m) 2 (37+(2-Key.address (station w m))-39*↑(ticks w)) := by
  have h := opening w m
  obtain ⟨a,j,p,e⟩ := Key.displacement h
  have l : -11≤Key.correction j := by unfold Key.correction;repeat' first | split | omega
  rw [show Key.correction (Key.index true)=0 from rfl] at e
  have d := enough w m
  have u := Back.past (Key.base h)
  intro i hi
  let k := i-143*(↑(ticks w)+1)
  have z : k<Key.address (station w m)-32*↑(ticks w) := by unfold k;omega
  have y : 2≤a := by omega
  rw [p.1 i (by omega),same (i:=Key.phase j+(i-a)) (j:=Key.phase j+(k-a))
    (by unfold k;omega),←p.1 k (by unfold k;omega),u _ z]
  apply same
  unfold k
  omega

theorem wall : Base (board w m) (start w m) 47 := by
  intro i hi
  unfold start at hi ⊢
  rw [plate w m _ (by omega)]
  apply same
  omega

theorem began : Key.begins (board w m) := ⟨_,plate w m⟩

theorem top : Top (board w m) (pos w m) (upper w) := by
  intro i
  change run (board w m) 0 _=_
  rw [board,Key.saved _ _ _ _ _ _ (by dsimp [pos,pin];omega),run,incoming,
    show (pos w m+↑i-pos w m).toNat=i by omega]

theorem delivered : Top (run (board w m) (ticks w)) (pin w m) (high (signal w)) := by
  have a := (top w m).run (ticks w)
  rw [arrival] at a
  intro i
  have g := a i
  rw [frame,show pos w m+↑i+↑(ticks w)=pin w m+↑i by unfold pos;omega] at g
  exact g

theorem data : run (board w m) (ticks w) (pin w m)=signal w := by
  have g := delivered w m 0
  rw [Int.natCast_zero,Int.add_zero] at g
  rw [g]
  cases signal w <;> rfl

theorem verdict : alarm.eventually (board w m) ↔
    target.marked (Focus.Path.state program w 3) := by
  rw [Prefix.hears,Key.exact (began w m) (opening w m),←pin,
    data,marked,signal,decide_eq_true_eq]

theorem positive (e : signal w=true) :
    first (board w m) (ticks w+3+26*(station w m+2)) :=
  Key.sent (began w m) (opening w m) ((data w m).trans e)

theorem quiet (e : ¬Halts CTS.next target.marked (CTS.initial program w)) :
    ∀ t,¬alarm.fires (run (board w m) t) :=
  fun t h => e ⟨3,(verdict w m).mp ⟨t,h⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Rejoin
