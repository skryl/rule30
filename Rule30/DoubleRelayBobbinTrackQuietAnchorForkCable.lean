import Rule30.DoubleRelayBobbinTrackQuietAnchorForkCoast

/-! A westbound low bit supplies an actual stationary alarm.
Any upper word can occupy the east of the moving boundary. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Fork
open Watched (alarm)
open Watched.Control
open Watched.Control.Motion
open Watched.Control.Motion.Vault
open Watched.Control.Motion.Vault.Ray (walk wire Report unit finish)
open Watched.Control.Twelve.Guard (countFor)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def back (b : Nat) := Motion.rail b (Store.train [] Watched.Control.probe)
def cable (b d x : Nat) := FeedRail.shift (Motion.distance b)
  (Motion.start (cmd d) (back b) x)
def tip (b d : Nat) : Int := ↑(Motion.width (cmd d)+Motion.distance b)+1
def waitFor (b d : Nat) := d+560+(30*countFor b+30)+1

theorem flat (b d x : Nat) :
    cable b d x=FeedRail.shift (Motion.width (cmd d)+Motion.distance b)
      (build (compile (cmd d) (back b)) x) := by
  rw [FeedRail.shifts]
  rfl

theorem bit (b d x : Nat) : cable b d x (tip b d)=x.testBit 0 := by
  rw [flat,tip,FeedRail.shift,show ∀v : Nat, (↑v:Int)+1-↑v=1 by intros;omega]
  rfl

theorem moves (b i j x : Nat) :
    run (cable b (i+j) x) i=cable b j (track x i) := by
  rw [cable,cable,FeedRail.moved,cmd,split,List.append_assoc]
  exact congrArg (FeedRail.shift (Motion.distance b)) (by
    have h := Motion.part (retain i x).1 (cmd j) (back b)
    rw [(span i).2] at h
    exact h)

theorem travel (b i j x : Nat) :
    run (cable b (i+j) x) i (tip b (i+j)-↑i)=x.testBit 0 := by
  have a : tip b (i+j)-↑i=tip b j := by rw [tip,tip,(size _).1,(size _).1];omega
  rw [moves,a,bit,(retain _ _).2]

private theorem roll (b x : Nat) :
    FeedRail.shift (Motion.distance b) (build (back b) x)=
    Twelve.start (countFor b) (countFor b) x (Store.train [] Watched.Control.probe) := by
  apply FeedRail.place _ _ (Twelve.extract _ _)
  intro j hj
  have f (z : Nat) : (Twelve.pack (countFor b) z).testBit j=(1992:Nat).testBit (j%12) := by
    have k : Watched.Match (Twelve.pack (countFor b) z >>> (12*(j/12))) 1992 12 :=
      Watched.Match.same (Twelve.count _ z (by omega))
    have u := k (j%12) (by omega)
    rw [Nat.testBit_shiftRight,show 12*(j/12)+j%12=j by omega] at u
    exact u
  rw [f,f]

theorem receive {b d x t : Nat} {z : Row} (a : run z t=cable b d x) (fit : t+d+560≤b) :
    Report z (t+waitFor b d) (x.testBit 0) := by
  obtain ⟨l,m⟩ := loaded d x
  have e : run z (t+(d+560))=
      Twelve.start (countFor b) (countFor b) (result (cmd d) x) (Store.train [] Watched.Control.probe) := by
    rw [run_add,a,cable,FeedRail.moved,←(size d).2,journey l,roll]
  have s := Twelve.Guard.buffered (d:=countFor b) (by unfold countFor;omega) e
  obtain ⟨u,v⟩ := Twelve.transfer m (countFor b) (Store.train [] Watched.Control.probe)
  rw [Twelve.phase,decide_eq_false (by unfold countFor;omega : ¬countFor b%2=1),
    Bool.xor_false] at u
  have g := s.trans v
  have k := Store.exact_time [] u
  rw [waitFor,←Nat.add_assoc,←Nat.add_assoc]
  cases y : x.testBit 0 <;> rw [y] at k
  · exact mt g.eventual.mp k
  exact g.completes (n:=1) k

theorem reads (b d x : Nat) (fit : d+560≤b) :
    Report (cable b d x) (waitFor b d) (x.testBit 0) := by
  simpa using receive (z:=cable b d x) (t:=0) (x:=x) (d:=d) (b:=b) rfl (by omega)

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Fork
