import Rule30.ForwardLoomHistoryPeriod

/-! The initialized upper band and the exact right edge at
every tick. An arbitrary delay is allowed here. -/
namespace Rule30.ForwardLoom.Duel.Layout
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Clock raw)
open Focus.Path (seed)
open Ruler (frame)
open Prefix (End)
open Rotor.Front.Pair.Compass.Pulse (Word)

variable {p : CTS.Program} (s : Layout p) (e t : Nat)

theorem upper (i : Int) (h : (seed p).tap (s.address+1)≤i) :
    run (s.start e) t (i+(↑t-s.offset))=frame (seed p).x ((seed p).P*e+t) i := by
  have g (r : Int) (l : s.tap-↑s.ticks≤r) :
      s.start e r=(fun j => (seed p).row e (j+s.offset)) r :=
    s.initial _ _ l
  have a := Ruler.same g t (i-s.offset) (by dsimp [offset,shift,origin,tap];omega)
  rw [frame,frame,show i-s.offset+↑t=i+(↑t-s.offset) by omega] at a
  rw [a,Ruler.add,frame]
  change run (fun j => (seed p).row e (j+s.offset)) t _=run ((seed p).row e) t _
  have move (x : Row) (d : Int) (k : Nat) (u : Int) :
      run (fun j => x (j+d)) k u=run x k (u+d) := by
    induction k generalizing u with
    | zero => rfl
    | succ k ih =>
      rw [run,run,step,step,ih,ih,ih]
      congr 2 <;> omega
  rw [move]
  congr 1
  omega

private theorem frameTop {x : Row} {a : Int} (h : End x a) (u : Nat) :
    End (frame x u) a := by
  induction u with
  | zero => simpa only [show frame x 0=x by funext i;rw [Ruler.origin]] using h
  | succ u ih =>
    rw [Ruler.add]
    have f (y : Row) (g : End y a) : End (frame y 1) a := by
      constructor
      · rw [frame,run,run,step,show a+↑(1:Nat)-1=a by omega,g.1,
          g.2 _ (by omega),g.2 _ (by omega)]
        rfl
      intro i hi
      rw [frame,run,run,step,g.2 _ (by omega),g.2 _ (by omega),g.2 _ (by omega)]
      rfl
    exact f _ ih

def ridge (p : CTS.Program) := (↑(raw p).length+1:Int)

theorem edge : End (run (s.start e) t) (ridge p+(↑t-s.offset)) := by
  have init : End (seed p).x (ridge p) := by
    apply frameTop (u:=1)
    change End (HeadSplit.header (raw p).length (Watched.pack (raw p))) (ridge p)
    exact ⟨by rw [HeadSplit.header,if_pos (.inr rfl)],HeadSplit.above _ _⟩
  have a := frameTop init ((seed p).P*e+t)
  have h : (seed p).tap (s.address+1)≤ridge p := by
    rw [Clock.tap,ridge,show (seed p).d=0 from rfl]
    omega
  constructor
  · rw [s.upper _ _ _ h]
    exact a.1
  intro j hj
  rw [show j=(j-(↑t-s.offset))+(↑t-s.offset) by omega,s.upper _ _ _ (by omega)]
  exact a.2 _ (by omega)

end Rule30.ForwardLoom.Duel.Layout
