import Rule30.BobbinRelayRailTwinStageTurnGatedDouble

/-!
A known forward train of four ticks already determines its last
four trits. The calculation therefore continues with no hypothesis
on the inverse marker at the earlier reference tick.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Double
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

structure LongFront (x : Tape) (n : Nat) (p : Trace) (d : Nat) (a : Trace) : Prop where
  length : p.length=15
  enough : 4≤d
  train : trace (steps x d) n d=past p d
  mark : Future (steps x d) n a

namespace LongFront

variable {x : Tape} {n d w k : Nat} {p a q b : Trace} {s : Forward.Track}

theorem recent (h : LongFront x n p d a) :
    trace (steps x d) n 4=(part p d ++ p).take 4 := by
  have b := h.enough
  have e : trace (steps x d) n 4=(past p d).take 4 := by
    have t := h.train
    have v := Profile.join (steps x d) n 4 (d-4)
    rw [show 4+(d-4)=d by omega,t] at v
    exact (List.take_left' (size _ _ _)).symm.trans (congrArg (List.take 4) v.symm)
  have u : (past p d ++ p).take 4=(past p d).take 4 :=
    List.take_append_of_le_length (by rw [past_len h.length];exact b)
  rw [e,←u,past,List.append_assoc]
  cases d/15 with
  | zero => rfl
  | succ k =>
    rw [Twin.train,List.append_assoc p,←List.append_assoc]
    apply List.take_append_of_le_length
    rw [List.length_append,h.length];omega

theorem move (t : Path) (hn : 2≤n) (e : t.good w (d%15) p a=true)
    (h : LongFront x n p d a) (v : Window x n t.span w.testBit) :
    LongFront x (n+t.span) t.next (d+t.extra) t.mark := by
  have pe (q : Trace) : part q (d%15)=part q d := by simp [part]
  simp only [Path.good,Bool.and_eq_true,beq_iff_eq,pe] at e
  obtain ⟨⟨⟨⟨⟨hq,hs⟩,stable⟩,walked⟩,split⟩,ok⟩ := e
  have z := steady hs stable
  have y := z.window v h.train
  have r := z.advance h.length hq y walked h.train
  have g := examine_ok hn y h.recent h.mark ok
  have u := splice hq r split g
  exact ⟨hq,by have := h.enough;omega,u.1,u.2⟩

theorem advance (hn : 2≤n) (e : Forward.inspect q b s w d p a=true)
    (h : LongFront x n p (15*k+d) a) (v : Window x n (Forward.length s) w.testBit) :
    LongFront x (n+Forward.length s) q (15*k+d+Forward.gain s) b := by
  induction s generalizing w d p a n with
  | nil =>
    simp only [Forward.inspect,Bool.and_eq_true,beq_iff_eq] at e
    rw [←e.1,←e.2]
    exact h
  | cons t s ih =>
    rw [Forward.length] at v
    rw [Forward.inspect,Bool.and_eq_true] at e
    have l : Window x n t.span (w % 2^t.span).testBit := by
      intro i hi
      simp [v i (by omega),Nat.testBit_mod_two_pow,hi]
    have y := move t hn (by rw [show (15*k+d)%15=d%15 by omega];exact e.1) h l
    rw [Forward.length,Forward.gain,←Nat.add_assoc,←Nat.add_assoc (15*k+d),
      Nat.add_assoc (15*k) d t.extra]
    apply ih (by omega) e.2 (by rw [←Nat.add_assoc];exact y)
    intro i hi
    rw [Nat.add_assoc,v _ (by omega),Nat.testBit_shiftRight]

end LongFront

def firstClock := digits "212020212121210"
def top : Nat := 0x760
def mid (a : Bool) := if a then digits "2012122012" else digits "20121221212"

variable {x : Tape} {n i j : Nat} {a : Bool}

private theorem prev (h : Rear.Ends x n i j a) :
    trace x n 4=pulse.take 4 ∨ trace x n 4=endMark.take 4 := by
  have e := h.back
  cases j with
  | zero => exact .inr (At.take (a:=endMark.take 4) (b:=endMark.drop 4) e).1
  | succ j => exact .inl (At.take (a:=pulse.take 4)
      (b:=pulse.drop 4++train pulse endMark j) e).1

private theorem actual (h : Rear.Ends x n i j a) :
    trace (steps x (15*i)) n 4=pulse.take 4 ∨
      trace (steps x (15*i)) n 4=endMark.take 4 := by
  cases i with
  | zero => exact prev h
  | succ i =>
    have e : At (steps x (15*(i+1))) n (train pulse [] (i+1)) := by
      rw [At,train_len,show pulse.length=15 by rfl,List.length_nil,Nat.add_zero]
      exact h.front.1
    exact .inl (At.take (a:=pulse.take 4) (b:=pulse.drop 4++train pulse [] i) e).1

theorem enter (hn : 2≤n) (h : Rear.Ends x n i j a) (w : Window x n 130 stem.testBit) :
    LongFront x (n+14) firstClock (15*i+9) (mid a) := by
  have l : Window x n 14 top.testBit := by
    have q : ∀k : Fin 14,stem.testBit k.val=top.testBit k.val := by decide +kernel
    intro k hk
    exact (w k (by omega)).trans (q ⟨k,hk⟩)
  have p : Steady pulse firstClock top 14 := by apply steady <;> decide +kernel
  have u : Window (steps x (15*i)) n 14 top.testBit := by
    intro k hk
    change drop (steps x (15*i)) n k=_
    rw [Repeat.before,h.front.1,fillLocalMany (x:=drop x n) (y:=top.testBit) l _ k hk]
    exact p.still i k hk
  have e : At (steps x (15*i)) n (train pulse [] i) := by
    rw [At,train_len,show pulse.length=15 by rfl,List.length_nil,Nat.add_zero]
    exact h.front.1
  have q : trace (steps x (15*i)) (n+14) (15*i)=past firstClock (15*i) := by
    have r := p.periods u i e
    rw [At,train_len,show firstClock.length=15 by rfl,List.length_nil,Nat.add_zero] at r
    rw [past,part,show 15*i%15=0 by omega,show 15*i/15=i by omega]
    exact r
  have v : Future (steps x (15*i)) (n+14) ((past firstClock 9).reverse ++ mid a) := by
    rcases actual h with t|t <;> exact examine_ok hn u t h.next (by cases a <;> decide +kernel)
  have k : past firstClock 9 ++ part firstClock (15*i)=past firstClock ((15*i)%15+9) := by
    rw [part,show 15*i%15=0 by omega]
    exact List.append_nil _
  have r := splice (k:=9) (by rfl) q k v
  exact ⟨rfl,by omega,r.1,r.2⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Double
