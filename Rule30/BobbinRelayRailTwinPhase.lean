import Rule30.BobbinRelayRailTwinMove
import Rule30.BobbinRelayRailTwinCheck

/-!
Whole periods and a partial last period. An arbitrarily long known
forward trace can be advanced through a record by checking one
period and a residual phase. The four most recent trits at the new
time also follow, including when the known trace has length zero.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

def part (p : Trace) (d : Nat) := p.drop (15-d%15)
def past (p : Trace) (d : Nat) := part p d ++ train p [] (d/15)

variable {p q a b : Trace} {w n l d : Nat} {x y : Tape}

theorem train_len (p a : Trace) (k : Nat) : (train p a k).length=p.length*k+a.length := by
  induction k with
  | zero => simp [train]
  | succ k ih => rw [train,List.length_append,ih,Nat.mul_succ];omega

theorem past_len (h : p.length=15) (d : Nat) : (past p d).length=d := by
  simp only [past,part,List.length_append,List.length_drop,train_len,h,List.length_nil]
  omega

theorem append_train (p : Trace) (k j : Nat) :
    train p [] (k+j) = train p [] k ++ train p [] j := by
  induction k with
  | zero => simp [train]
  | succ k ih => rw [Nat.succ_add,train,train,ih,List.append_assoc]

theorem past_more (q : Trace) (d k : Nat) :
    past q (d+k)=past q (d%15+k) ++ train q [] (d/15) := by
  unfold past part
  rw [show (d+k)%15=(d%15+k)%15 by omega,
    show (d+k)/15=(d%15+k)/15+d/15 by omega,append_train,List.append_assoc]

theorem fill_append (a b : Trace) (x : Tape) :
    fillTrace (a++b) x=fillTrace a (fillTrace b x) := by
  induction a with
  | nil => rfl
  | cons q t ih => rw [List.cons_append,fillTrace,fillTrace,ih]

def Steady (p q : Trace) (w l : Nat) :=
  walk p w.testBit l=q ∧ ∀i : Fin l, fillTrace p w.testBit i.val=w.testBit i.val

theorem steady (h : walk p w.testBit l=q)
    (e : Repeat.manyBits p w % 2^l=w % 2^l) : Steady p q w l := by
  refine ⟨h,fun i => ?_⟩
  have f := congrArg (fun m : Nat => m.testBit i.val) e
  simpa [Repeat.many_ok,Nat.testBit_mod_two_pow,i.isLt] using f

theorem Steady.still (h : Steady p q w l) (k : Nat) :
    ∀i<l,fillTrace (train p [] k) w.testBit i=w.testBit i := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    intro i hi
    rw [train,fill_append,fillLocalMany ih _ _ hi]
    exact h.2 ⟨i,hi⟩

theorem Steady.sweep (h : Steady p q w l) (v : Window x n l w.testBit)
    (e : At x n p) : At x (n+l) q := by
  have f := (v.sweep e).trans h.1
  have g := (congrArg List.length f).symm.trans (size _ _ _)
  unfold At
  rw [g];exact f

theorem Steady.periods (h : Steady p q w l) (v : Window x n l w.testBit) (k : Nat)
    (e : At x n (train p [] k)) : At x (n+l) (train q [] k) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    obtain ⟨f,g⟩ := At.take (a:=p) (b:=train p [] k) e
    have len := (congrArg List.length ((v.sweep f).trans h.1)).symm.trans (size _ _ _)
    rw [train]
    exact (h.sweep v f).extend (by rw [len];exact ih (v.cycle f h.2) g)

theorem Steady.window (h : Steady p q w l) (v : Window x n l w.testBit)
    (e : trace (steps x d) n d=past p d) :
    Window (steps x d) n l (Repeat.manyBits (part p d) w).testBit := by
  intro i hi
  change drop (steps x d) n i=_
  rw [Repeat.before,e,fillLocalMany (x:=drop x n) (y:=w.testBit) v _ i hi,past,
    fill_append,fillLocalMany (h.still _) _ i hi,Repeat.many_ok]

theorem Steady.advance (h : Steady p q w l) (hp : p.length=15) (hq : q.length=15)
    (v : Window x n l (Repeat.manyBits (part p d) w).testBit)
    (walked : walk (part p d) (Repeat.manyBits (part p d) w).testBit l=part q d)
    (e : trace x n d=past p d) :
    trace x (n+l) d=past q d := by
  have a : At x n (past p d) := by unfold At;rw [past_len hp];exact e
  obtain ⟨f,g⟩ := At.take (a:=part p d) (b:=train p [] (d/15)) a
  have z := (v.sweep f).trans walked
  have len := (congrArg List.length z).symm.trans (size _ _ _)
  rw [←Repeat.many_ok] at v
  have r := h.periods (Window.restore f v) _ g
  have t : At x (n+l) (past q d) :=
    At.extend (a:=part q d) (b:=train q [] (d/15))
      (by unfold At;rw [len];exact z) (by rw [len];exact r)
  unfold At at t
  rwa [past_len hq] at t

theorem recent (hp : p.length=15) (v : At x n p) (e : trace (steps x d) n d=past p d) :
    trace (steps x d) n 4=(part p d ++ p).take 4 := by
  have z : trace (steps x d) n (d+p.length)=past p d ++ p := by
    rw [Profile.join,reverse_cancel,e,show trace x n p.length=p from v]
  have g : trace (steps x d) n 4=(past p d ++ p).take 4 := by
    rw [←z,show d+p.length=4+(d+11) by omega,Profile.join]
    exact (List.take_left' (size _ _ _)).symm
  rw [g,past,List.append_assoc]
  cases d/15 with
  | zero => rfl
  | succ k =>
    rw [train,List.append_assoc p,←List.append_assoc]
    apply List.take_append_of_le_length
    rw [List.length_append,hp];omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin
