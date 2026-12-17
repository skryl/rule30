import Rule30.TrackLyricWestProbeBinary

/-! The capture length depends only on the initial size and the
command number. Neither parameter is an input to the reply. -/
namespace Rule30.TrackLyric.West.Probe.Sync
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Stretch (high exponent dyadic rawData)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 1600

def capture (p : CTS.Program) (f : Nat → Pair) (N k T : Nat) :=
  let d := interval p N k
  rawData f (T-d) d
def observed (p : CTS.Program) (w : Word) (k t : Nat) :=
  capture p (trace p w) w.length k (date p w k t)
def recover (p : CTS.Program) (H : Nat) := (tail H-1)/2^exponent p
def wait (p : CTS.Program) (H : Nat) :=
  let h := recover p H
  2*lead H*(8^stride p-1)+gap p h ((read h).getD false)
def reply (p : CTS.Program) (v : List Pair) :=
  if positiveBit (high v) then none else some (wait p (high v))

variable {p : CTS.Program} {w u : Word} {k t H : Nat} {a : Bool}

theorem length (p : CTS.Program) (w : Word) (k t : Nat) :
    (observed p w k t).length=interval p w.length k := by
  simp [observed,capture,rawData]

theorem ample (o : opening p w k t) (i : 0<k) (l : large p w k) :
    let D := interval p w.length k
    let T := date p w k t
    D<T ∧ T+extent p w+2≤2*D := by
  have a := inside o l
  have c := early o i
  rw [span] at c
  have z := Nat.two_pow_pos (depth p w.length k)
  rw [interval,date,span]
  dsimp only
  omega

theorem actual (o : opening p w k t) (i : 0<k) (l : large p w k) :
    high (observed p w k t)=2^exponent p*
      (block p w.length k+(Queue.body w+1+scale k (line p w k)))+1 := by
  obtain ⟨c,e⟩ := ample o i l
  have y : 0<interval p w.length k := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  let R := interval p w.length k
  let T := date p w k t
  have g : T=R+(T-R) := (Nat.add_sub_of_le (Nat.le_of_lt c)).symm
  have a : high (observed p w k t)=Probe.size T (extent p w) := by
    change high (rawData (trace p w) (T-R) R)=_
    change R<T at c
    change T+extent p w+2≤2*R at e
    have : 0<R := y
    generalize R=r at *
    cases r with
    | zero => contradiction
    | succ r =>
      rw [high,Stretch.suffix,show T-(r+1)+(r+1)=T by omega,
        trace,short (edge p w) (by omega) (by omega)]
  have z := (measured o).1
  have d : Queue.stamp p w=period p*(Queue.body w+1)+1 := by
    rw [Queue.stamp,Queue.formula,Nat.pow_zero,Nat.one_mul];rfl
  rw [a,Probe.size,extent,Nat.mul_add,Nat.mul_add]
  unfold T date epoch
  rw [(dyadic p).1,Nat.mul_assoc] at z d ⊢
  omega

theorem measurement (o : opening p w k t) (i : 0<k) (l : large p w k) :
    let H := high (observed p w k t)
    2*lead H=epoch p w.length k ∧
      recover p H=Queue.body w+1+scale k (line p w k) ∧
      (positiveBit H=true ↔ line p w k=[]) := by
  obtain ⟨a,b,c⟩ := coordinate p w k i l (actual o i l)
  refine ⟨?_,?_,c⟩
  · rw [lead,a,Nat.pow_add,Nat.pow_mul,epoch,block,(dyadic p).1,Nat.mul_assoc]
  rw [recover,b,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]

theorem stop (o : opening p w k t) (i : 0<k) (l : large p w k) (z : line p w k=[]) :
    reply p (observed p w k t)=none := by
  rw [reply,if_pos ((measurement o i l).2.2.mpr z)]

theorem advance (o : opening p w k t) (i : 0<k) (l : large p w k)
    (b : w≠[]) (e : line p w k=a::u) :
    let T := date p w k t
    let d := wait p (high (observed p w k t))
    reply p (observed p w k t)=some d ∧
      T+d=date p w (k+1) (t+period p*Queue.cost p (3*k) a u) := by
  obtain ⟨f,h,c⟩ := measurement o i l
  have z : line p w k≠[] := by rw [e];simp
  have y : Empty.width (recover p (high (observed p w k t)))=Empty.tailAt p w k :=
    field h b (by unfold large Empty.tailAt at l;omega) z
  have r := reading h
  rw [e,List.head?_cons] at r
  refine ⟨if_neg (fun g => z (c.mp g)),?_⟩
  dsimp only [wait]
  rw [f,r,Option.getD_some,gap,decoded h,y,date,date,next,Queue.cost,Queue.limit,
    Empty.tailAt,e,show 3*k+3+3*u.length=3*(k+(a::u).length) by simp;omega,Nat.pow_mul,show (2:Nat)^3=8 by rfl]
  have g := Nat.pow_pos (n:=stride p) (by decide : 0<8)
  rw [Nat.mul_sub,Nat.mul_one]
  have j := Nat.le_mul_of_pos_right (epoch p w.length k) g
  omega

end Rule30.TrackLyric.West.Probe.Sync
