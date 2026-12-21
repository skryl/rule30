import Rule30.BobbinLogicReturnCyclerRelayHeadLog

/-! Reduce every legal startup, with two arbitrary independent
registers, to one of two short inputs. Their logs retain all phase-one
highs and can only lose intervening high labels. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Relay.Choice.Head
open HiddenTile.Ivy.Fifo (line)
open Action (act)
open Drift (Sends)
open Reel (ticks)
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 850000

theorem front (k m : Nat) {x n : Nat} (l : x≤n) :
    Short (request k) (layout k x (code 0)) (layout k n (code m)) := by
  have a := (Short.refl _ _).join
    (Short.fewer (firstZero k).1.1 _ _ l) (entrance k).1
  have d : Short (request k) (data true x) (data true n) :=
    a.join (Short.refl _ _) rfl
  have e : act (data true x) (request k)=reply k :=
    ((Relay.run true k x).thenRun (transfer true (Relay.count true k x))).1
  have g := Drift.realizes (fromPhase k true) (Choice.quiet k)
    (gap true (fun _ => []) ++ left) ((fromSize k true).trans (sizeStill _).symm)
  have f := (Short.refl _ _).join
    (Short.fewer (stays (6*k+6) 1).1 0 m (Nat.zero_le _)) g.1
  exact d.join ((f.join (Short.refl _ _) rfl).join (Short.refl _ _) rfl) e

theorem less {k x n : Nat} {b : Bool} (l : x≤n) (a : Hits k x b) (h : Hits k n b) :
    Short (flow b) (fields true (x+k)) (fields true (n+k)) := by
  have all (j : Nat) :
      Short (flow b) (fields true (x+k)) (fields true (x+k+5*j)) := by
    let u := markL true++ticks 3 (x+k)
    let p := act u (flow b)
    have z := (excess p (by intro v;have t:=congrArg List.length v;unfold p at t
                            rw [Action.length] at t;contradiction)).1
    have f (r : Nat) : act (ticks 3 (5*r)) p=p := by
      induction r with
      | zero => exact Action.none _
      | succ r ih =>
        rw [Nat.mul_succ,Reel.ticks_add,Action.append,ih,z]
    have w := (Short.refl _ _).join (Short.erase (f j)) (show act u (flow b)=p from rfl)
    rw [List.append_nil] at w
    have g := w.join (Short.refl _ (markR true)) rfl
    rw [fields,fields,Reel.ticks_add _ _ (5*j),←List.append_assoc]
    exact g
  unfold Hits at a h
  obtain ⟨j,g⟩ := Nat.exists_eq_add_of_le (show (x+k)/5≤(n+k)/5 by omega)
  have v := all j
  rw [show x+k+5*j=n+k by omega] at v
  exact v

theorem gapShort (b : Bool) (m : Nat) :
    Short (signal b++rest b) (program true (code 0)) (program true (code m)) := by
  have a : Sends (signal b++rest b) (gap true (fun _ => [])) (signal b++still 31) [] :=
    (emitBoth b (fun c => Drift.convert (laneStart true c) (still 31) [])).thenRun
      (Drift.realizes _ _ _ (by cases b <;> rfl))
  have g := a.join ((beginAt b).thenRun (Sends.empty (still 31)))
  have l : Sends (lane b) [0] (lane b) [0] := by cases b <;> exact ⟨rfl,rfl⟩
  have f := l.thenRun (stays 31 1)
  have e := (Short.refl _ _).join (Short.fewer f.1 0 m (Nat.zero_le _)) g.1
  have t := e.join (Short.refl _ (right++program false (.last writer))) rfl
  simpa only [code,program,hold,List.append_assoc] using t

def book (k n m : Nat) := log (seed k n m) 0 (stamp (seed k n m) (launch k))

theorem chapters {k n : Nat} {b : Bool} (h : Hits k n b) (m : Nat) :
    book k n m =
      audit (request k) (layout k n (code m)) ++
      audit (flow b) (fields true (n+k)++program true (code m)) ++
      (target b (code m)).ones := by
  let w := seed k n m
  have r : Fifo.read w (stamp w 0)=⟨0,layout k n (code m)⟩ := by
    rw [Fifo.exact,turns]
    exact Energy.install _ _
  have a := ((Relay.run true k n).thenRun (transfer true (n+k))).join (load k true (code m))
  have e : act (layout k n (code m)) (request k)=clock k := a.1
  have f := logged r (show 0::act (layout k n (code m)) (request k)=request k++[4] by
    rw [e,fit])
  rw [(size k).1,Nat.zero_add,stamp,log,List.nil_append] at f
  have y : Fifo.read w (stamp w (6*k+6))=⟨4,fields true (n+k)++program true (code m)⟩ := by
    unfold w
    rw [Fifo.exact,seed,tape,Energy.install,computed]
  have z := (empty (b:=b) (n:=n+k) h).join (deliver b true (code m))
  have q : 4::act (fields true (n+k)++program true (code m)) (flow b)=flow b++[1] := by
    rw [z.1,flow,toLast,List.cons_append,List.append_assoc]
    rfl
  have p := logged y q
  rw [show (flow b).length=35 by cases b <;> rfl,f] at p
  have v := logPrefix (w:=w) (t:=stamp w (time k)) (y:=[]) (List.append_nil _).symm
  change log w _ _=(Fifo.read w (stamp w (time k))).ones at v
  have o := binary h (code m)
  dsimp only at o
  change Fifo.read w (stamp w (time k))=target b (code m) at o
  rw [o] at v
  change log w 0 (stamp w (time k+1))=_
  rw [stamp,logJoin,Nat.zero_add,v,show time k=6*k+6+35 by rfl,p]

def least (k : Nat) (b : Bool) := (label b+5-k%5)%5

theorem minimum {k n : Nat} {b : Bool} (h : Hits k n b) :
    Hits k (least k b) b ∧ least k b≤n := by
  unfold Hits least at *
  cases b <;> simp only [label,if_true,Bool.false_eq_true,if_false] at * <;> omega

theorem reduced {k n : Nat} {b : Bool} (h : Hits k n b) (m : Nat) :
    (book k (least k b) 0).Sublist (book k n m) ∧
    (book k (least k b) 0).count 1=(book k n m).count 1 := by
  obtain ⟨a,l⟩ := minimum h
  constructor
  · have z := (less l a h).join (gapShort b m)
      (empty (n:=least k b+k) (b:=b) a).1
    rw [chapters a,chapters h]
    exact ((front k m l).trail.append z.trail).append
      (List.sublist_append_right (ticks 0 m) (writer b).ones)
  · rw [book,book,logCount,logCount,startup a,startup h]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Relay.Choice.Head
