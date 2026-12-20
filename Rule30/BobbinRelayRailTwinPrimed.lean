import Rule30.BobbinRelayRailTwinAdvance

/-!
Only the last four trits before a front launch are needed by the local
checker. A new record can start even when its first full incoming
pulse is still absent.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

structure Primed (x : Tape) (n : Nat) (p : Trace) (d : Nat) (a : Trace) : Prop where
  length : p.length=15
  incoming : trace x n 4=p.take 4
  train : trace (steps x d) n d=past p d
  mark : Future (steps x d) n a

namespace Primed

variable {x : Tape} {n d w k : Nat} {p a q b : Trace} {s : Forward.Track}

theorem cross_take (p : Trace) (b : Bool) (r : Nat) :
    cross (p.take r) b=(cross p b).take r := by
  induction r generalizing p b with
  | zero => simp [cross]
  | succ r ih => cases p <;> simp [cross,ih]

theorem walk_take (p : Trace) (y : Tape) (l : Nat) :
    walk (p.take 4) y l=(walk p y l).take 4 := by
  induction l with
  | zero => rfl
  | succ l ih => rw [walk,ih,cross_take,walk]

theorem recent (h : Primed x n p d a) :
    trace (steps x d) n 4=(part p d ++ p).take 4 := by
  have z : trace (steps x d) n (d+4)=past p d ++ p.take 4 := by
    rw [Profile.join,reverse_cancel,h.train,h.incoming]
  have e : trace (steps x d) n 4=(past p d ++ p.take 4).take 4 := by
    rw [←z,Nat.add_comm d 4,Profile.join]
    exact (List.take_left' (size _ _ _)).symm
  have f (t : Trace) : (t ++ p.take 4).take 4=(t ++ p).take 4 := by
    rw [List.take_append_eq_append_take,List.take_append_eq_append_take,
      List.take_take,Nat.min_eq_left (by omega)]
  rw [e,f,past,List.append_assoc]
  cases d/15 with
  | zero => rfl
  | succ k =>
    rw [Twin.train,List.append_assoc p,←List.append_assoc]
    apply List.take_append_of_le_length
    rw [List.length_append,h.length];omega

theorem move (t : Path) (hn : 2≤n) (e : t.good w (d%15) p a=true)
    (h : Primed x n p d a) (v : Window x n t.span w.testBit) :
    Primed x (n+t.span) t.next (d+t.extra) t.mark := by
  have pe (q : Trace) : part q (d%15)=part q d := by simp [part]
  simp only [Path.good,Bool.and_eq_true,beq_iff_eq,pe] at e
  obtain ⟨⟨⟨⟨⟨hq,hs⟩,stable⟩,walked⟩,split⟩,ok⟩ := e
  have z := steady hs stable
  have y := z.window v h.train
  have r := z.advance h.length hq y walked h.train
  have g := examine_ok hn y h.recent h.mark ok
  have u := splice hq r split g
  refine ⟨hq,?_,u.1,u.2⟩
  rw [v.sweep h.incoming,walk_take,hs]

theorem advance (hn : 2≤n) (e : Forward.inspect q b s w d p a=true)
    (h : Primed x n p (15*k+d) a) (v : Window x n (Forward.length s) w.testBit) :
    Primed x (n+Forward.length s) q (15*k+d+Forward.gain s) b := by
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

theorem ready (h : Primed x n p d a) (u : At x n p) : Ready x n p d a :=
  ⟨h.length,u,h.train,h.mark⟩

end Primed
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin
