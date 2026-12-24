import Rule30.BobbinRelayRailTwinStageTurnGatedCommon
import Rule30.BobbinRelayRailTwinStageTurnStart

/-!
The first 91 rays turn a rear zero into a one-cell contact 24 ticks
earlier. The first 35 rays also start an ordinary forward path, even
when the incoming front or rear count vanishes.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Rear
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 65000000

structure Ends (x : Tape) (n i j : Nat) (a : Bool) : Prop where
  back : At x n (train pulse endMark j)
  front : Ahead x n i
  next : Future (steps x (15*i)) n (lead a)

def stem : Nat := 0x570f9407a8188be1525c760
def edge := digits "10212020212121210212020"
def profile (c : Bool) := edge ++ [if c then hot else cold]
def top : Nat := 0x61525c760
def mid (a : Bool) := if a then digits "20202120" else digits "2020202020"

variable {x : Tape} {n i j : Nat} {a : Bool}

theorem history (h : Ends x n i j a) (w : Window x n 91 stem.testBit) :
    trace x (n+91) 24=profile (j != 0) := by
  have p := h.back
  cases j with
  | zero =>
    exact soundFor lastFive_ok (a:=endMark) (d:=2) p w
      (b:=profile false) (by decide +kernel)
  | succ j =>
    cases j with
    | zero =>
      have e : At x n ((train pulse endMark 1).take 24) :=
        (At.take (b:=(train pulse endMark 1).drop 24) p).1
      exact (w.sweep e).trans (by decide +kernel)
    | succ j =>
      have e : At x n ((pulse++pulse).take 24) :=
        (At.take (b:=pulse.drop 9 ++ train pulse endMark j) p).1
      rw [bne_iff_ne.mpr (show j+1+1≠0 by omega)]
      exact (w.sweep e).trans (by decide +kernel)

private theorem prev (h : Ends x n i j a) :
    trace x n 4=pulse.take 4 ∨ trace x n 4=endMark.take 4 := by
  have e := h.back
  cases j with
  | zero => exact .inr (At.take (a:=endMark.take 4) (b:=endMark.drop 4) e).1
  | succ j => exact .inl (At.take (a:=pulse.take 4)
      (b:=pulse.drop 4++train pulse endMark j) e).1

private theorem actual (h : Ends x n i j a) :
    trace (steps x (15*i)) n 4=pulse.take 4 ∨
      trace (steps x (15*i)) n 4=endMark.take 4 := by
  cases i with
  | zero => exact prev h
  | succ i =>
    have e : At (steps x (15*(i+1))) n (train pulse [] (i+1)) := by
      rw [At,train_len,show pulse.length=15 by rfl,List.length_nil,Nat.add_zero]
      exact h.front.1
    exact .inl (At.take (a:=pulse.take 4) (b:=pulse.drop 4++train pulse [] i) e).1

theorem enter (hn : 2≤n) (h : Ends x n i j a) (w : Window x n 91 stem.testBit) :
    Primed x (n+35) pulse (15*i+27) (mid a) := by
  have l : Window x n 35 top.testBit := by
    have q : ∀k : Fin 35,stem.testBit k.val=top.testBit k.val := by decide +kernel
    intro k hk
    exact (w k (by omega)).trans (q ⟨k,hk⟩)
  have p : Steady pulse pulse top 35 := by apply steady <;> decide +kernel
  have u : Window (steps x (15*i)) n 35 top.testBit := by
    intro k hk
    change drop (steps x (15*i)) n k=_
    rw [Repeat.before,h.front.1,fillLocalMany (x:=drop x n) (y:=top.testBit) l _ k hk]
    exact p.still i k hk
  have e : At (steps x (15*i)) n (train pulse [] i) := by
    rw [At,train_len,show pulse.length=15 by rfl,List.length_nil,Nat.add_zero]
    exact h.front.1
  have q : trace (steps x (15*i)) (n+35) (15*i)=past pulse (15*i) := by
    have r := p.periods u i e
    rw [At,train_len,show pulse.length=15 by rfl,List.length_nil,Nat.add_zero] at r
    rw [past,part,show 15*i%15=0 by omega,show 15*i/15=i by omega]
    exact r
  have v : Future (steps x (15*i)) (n+35) ((past pulse 27).reverse ++ mid a) := by
    rcases actual h with t|t <;> exact examine_ok hn u t h.next (by cases a <;> decide +kernel)
  have k : past pulse 27 ++ part pulse (15*i)=past pulse ((15*i)%15+27) := by
    rw [part,show 15*i%15=0 by omega]
    exact List.append_nil _
  have r := splice (k:=27) (by rfl) q k v
  refine ⟨rfl,?_,r.1,r.2⟩
  rcases prev h with t|t <;> exact (l.sweep t).trans (by decide +kernel)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Rear
