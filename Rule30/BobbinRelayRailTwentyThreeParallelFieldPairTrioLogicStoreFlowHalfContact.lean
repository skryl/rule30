import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicStoreFlowHalfWire

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
At the right edge of the holder the inverse history is Q¹² with the leading tick removed. One ordinary update makes the next command a bare literal.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Trio

variable {u v z : Trace} {w y : Tape → Tape} {m l j : Nat}

namespace Logic

variable {α : Type}

namespace Store

namespace Flow

namespace Half.Wiring
open Field.Crystal

theorem inversePanel (g : Panel u v w n i) (s : Tape) (k : Nat) :
    reserve k (w s)=w (reserve k s) := by
  have q := g.shift (reserve k s) k
  rw [reserve,Repeat.packed] at q
  rw [reserve,reserve,←q,Repeat.unpacked]

theorem remaining (b : Bool) (s : Tape) :
    Repeat.unscan phase (Store.block b s)=fill hot (Store.block b (reserve 12 s)) := by
  rw [←inversePanel (writeBit false b),reserve,phaseSplit,←Aligned.consecutive]
  exact (Repeat.fillSend _ _).symm

def rest (o : Op) (s : Tape) :=
  reserve 12 (release (prefixTape o.key.word
    (Project.select o.bit (reserve 8 (reserve 14 (reserve 303 s))))))

theorem flatten (o : Op) (b : Bool) (s : Tape) :
    load (o.stock b s)=shoulder (fill hot (Store.block b (rest o s))) := by
  rw [load,gate,receiver,Op.stock,
    inversePanel (Project.write Prod.snd (false,false)),o.moveReserve,o.moveReserve]
  let t := release (prefixTape o.key.word
    (Project.select o.bit (reserve 8 (reserve 14 (reserve 303 s)))))
  change assemble Aligned.route (Repeat.unscan (stack 5)
    (head (Repeat.unscan preamble.reverse (post (Store.block b t)))))=_
  rw [Aligned.stageInverse head 82,Aligned.consecutive,Aligned.stageInverse post 1366]
  change shoulder (Repeat.unscan (walk prior (post empty) 1366) (Store.block b t))=_
  rw [restored,remaining]
  rfl

private theorem first (b c : Bool) (s : Tape) (j : Nat) (h : j<4) :
    fill hot (Store.block b s) j=fill hot (Store.block c s) j := by
  have q (b : Bool) (i : Nat) (l : i<4) :
      Store.block b s i=(Field.raw true).testBit i := by
    cases b <;> exact if_pos (by omega : i<20)
  have g (i : Nat) (l : i<4) : Store.block b s i=Store.block c s i := by
    rw [q _ _ l,q _ _ l]
  match j with
  | 0 => rw [fill,fill,g _ (by decide)]
  | 1 => rw [fill,fill,g 0 (by decide),g 1 (by decide)]
  | j+2 => rw [fill,fill,push,push,g _ (by omega),g _ (by omega),g _ (by omega)]

private theorem lastBit (p : Prefix w n) (x : Tape) (i : Nat) :
    steps (w (fill hot x)) 1 (n+(i+4))=steps x 2 (i+4) := by
  have e (j : Nat) : w (fill hot x) (n+(j+2))=push x (j+2) := by
    change drop (w (fill hot x)) n (j+2)=_
    rw [p.endAt,fill]
  change push (w (fill hot x)) (n+i+2+2)=push (push x) (i+2+2)
  rw [push,push]
  have e1 : w (fill hot x) (n+i+2+2)=push x (i+2+2) := e (i+2)
  have e2 : w (fill hot x) (n+i+2+1)=push x (i+2+1) := e (i+1)
  have e3 : w (fill hot x) (n+i+2)=push x (i+2) := e i
  rw [e1,e2,e3]

theorem switchContact (p : Prefix w n) (b c : Bool) (s : Tape) :
    steps (w (fill hot (Store.block b s))) 1 =
      RingScan.replace (steps (w (fill hot (Store.block c s))) 1) (n+27) b := by
  funext j
  rw [RingScan.replace]
  by_cases l : j<n+4
  · rw [if_neg (by omega)]
    refine Machine.Fixed.tickSame ?_ _ _ l
    intro i h
    by_cases a : i<n
    · exact p.same _ _ _ a
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : n≤i)
    change drop (w _) n i=drop (w _) n i
    rw [p.endAt,p.endAt]
    exact first _ _ _ _ (by omega)
  obtain ⟨i,q⟩ := Nat.exists_eq_add_of_le (by omega : n+4≤j)
  have r := congrFun (Store.switch (append []) b c s) (i+4)
  rw [RingScan.replace] at r
  rw [show j=n+(i+4) by omega,lastBit p,lastBit p]
  simp only [Nat.add_left_cancel_iff]
  exact r

end Half.Wiring

end Flow

end Store

end Logic

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
