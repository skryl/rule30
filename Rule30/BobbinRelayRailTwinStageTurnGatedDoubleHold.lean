import Rule30.BobbinRelayRailTwinStageTurnGatedDoubleWire

/-!
Nineteen complete pulses restore the whole command stream. The same
proof tracks the 28-trit preparation phase on every unused record,
so the western exterior is independent of both operands.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Double
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 59000000

structure Scheduled (x : Tape) (n d : Nat) : Prop where
  future : At (steps x (15*d)) n (train pulse [] d)
  earlier : At x n phase

variable {x s : Tape} {n i j k l w time : Nat} {b c p : Bool} {f : Program}

namespace Scheduled

private theorem part (z : Scheduled x n time) (h : Window x n l w.testBit)
    (b : Steady pulse pulse w l) :
    Window (steps x (15*time)) n l w.testBit ∧ Scheduled x (n+l) time := by
  have e : trace (steps x (15*time)) n (15*time)=train pulse [] time := by
    have v := z.future
    rw [At,train_len,show pulse.length=15 by rfl,List.length_nil,Nat.add_zero] at v
    exact v
  have u : Window (steps x (15*time)) n l w.testBit := by
    intro k hk
    change drop (steps x (15*time)) n k=_
    rw [Repeat.before,e,fillLocalMany (x:=drop x n) (y:=w.testBit) h _ k hk]
    exact b.still time k hk
  refine ⟨u,b.periods u time z.future,?_⟩
  obtain ⟨r,v⟩ := At.take (a:=pulse) (b:=pulse.take 13) z.earlier
  apply (b.sweep h r).extend
  have trim (l : Nat) : walk (pulse.take 13) w.testBit l=(walk pulse w.testBit l).take 13 := by
    induction l with
    | zero => rfl
    | succ l ih => rw [walk,ih,Primed.cross_take,walk]
  exact ((h.cycle r b.2).sweep v).trans (by rw [trim,b.1])

private theorem half (z : Scheduled x n time) (d : drop x n=partWord c p s) :
    Window (steps x (15*time)) n 979 (drop x n) ∧ Scheduled x (n+979) time ∧ drop x (n+979)=s := by
  obtain ⟨h,e⟩ := Stage.unpack d
  obtain ⟨u,t⟩ := Stage.unpack e
  obtain ⟨v,y⟩ := z.part h (steadyBits c)
  have a : Window (steps x (15*time)) (n+266) 713 (if p then Race.plus else Race.minus) ∧
      Scheduled x (n+266+713) time := by
    cases p
    · exact y.part (w:=Race.minusBits) u (by apply steady <;> decide +kernel)
    exact y.part (w:=Race.plusBits) u (by apply steady <;> decide +kernel)
  refine ⟨?_,a.2,t⟩
  intro r hr
  by_cases l : r<266
  · exact (v r l).trans (h r l).symm
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 266≤r by omega)
  simp only [drop,←Nat.add_assoc]
  exact (a.1 k (by omega)).trans (u k (by omega)).symm

private theorem move (z : Scheduled x n time) (d : drop x n=stock f k) :
    Window (steps x (15*time)) n 1958 (drop x n) ∧
    Scheduled x (n+1958) time ∧ drop x (n+1958)=stock f (k+1) := by
  obtain ⟨v,y,u⟩ := z.half (s:=partWord (f k).d true (stock f (k+1)))
    (p:=false) (d.trans (expose f k))
  obtain ⟨w,b,t⟩ := y.half u
  refine ⟨?_,b,t⟩
  intro r hr
  by_cases l : r<979
  · exact v r l
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 979≤r by omega)
  simp only [drop,←Nat.add_assoc]
  exact w k (by omega)

theorem all (z : Scheduled x n time) (d : drop x n=stock f 0) (k : Nat) :
    Scheduled x (n+1958*k) time ∧ drop x (n+1958*k)=stock f k := by
  induction k with
  | zero => exact ⟨z,d⟩
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact (ih.1.move ih.2).2

theorem restore (z : Scheduled x n time) (d : drop x n=stock f 0) :
    drop (steps x (15*time)) n=stock f 0 := by
  apply Eq.trans _ d
  funext r
  let k := r/1958
  let l := r%1958
  have b : l<1958 := Nat.mod_lt _ (by decide)
  obtain ⟨u,t⟩ := z.all d k
  have q := (u.move t).1 l b
  rw [drop,drop,show n+r=n+1958*k+l by unfold k l;omega]
  exact q

end Scheduled

private theorem attach (time j : Nat) (m : Trace) :
    train pulse [] time ++ train pulse m j=train pulse m (j+time) := by
  induction time with
  | zero => rfl
  | succ k ih =>
    rw [train,List.append_assoc,ih,show j+(k+1)=j+k+1 by omega,train]

theorem delay (h : Pair x n (lead b) (marker b) (i+time) (j+4)) :
    Pair (steps x (15*time)) n (lead b) (marker b) i (j+4+time) ∧ Scheduled x n time := by
  have z : steps x (15*(i+time))=steps (steps x (15*time)) (15*i) := by
    rw [Nat.mul_add,Nat.add_comm (15*i),steps_add]
  have t := h.forward.train
  rw [past,part,show 15*(i+time)%15=0 by omega,show 15*(i+time)/15=i+time by omega,
    show pulse.drop (15-0)=[] by rfl,List.nil_append,append_train] at t
  have size (r : Nat) : (train pulse [] r).length=15*r := by rw [train_len];rfl
  have r : At (steps (steps x (15*time)) (15*i)) n (train pulse [] i++train pulse [] time) := by
    rw [At,List.length_append,size,size,←z,←Nat.mul_add]
    exact t
  obtain ⟨u,v⟩ := At.take r
  rw [size,reverse_cancel] at v
  have w := h.backward
  have f : At (passes (steps x (15*time)) (train pulse [] time).length) n
      (train pulse (marker b) (j+4)) := by
    rw [size,reverse_cancel];exact w
  have e := v.extend f
  rw [attach] at e
  have a : trace (steps x (15*time)) n 4=pulse.take 4 := by
    have g := e
    rw [show j+4+time=(j+time+3)+1 by omega] at g
    exact (At.take (a:=pulse.take 4) (b:=pulse.drop 4++train pulse (marker b) (j+time+3)) g).1
  have m := h.forward.mark
  rw [z] at m
  refine ⟨⟨⟨rfl,a,?_,m⟩,e⟩,v,?_⟩
  · rw [At,size] at u
    rw [past,part,show 15*i%15=0 by omega,show 15*i/15=i by omega]
    exact u
  exact (At.take (a:=phase) (b:=pulse.drop 13++train pulse (marker b) (j+2)) w).1

theorem later (h : Pair x n (lead b) (marker b) (i+19) (j+4)) :
    Pair (steps x 285) n (lead b) (marker b) i (j+23) ∧ Scheduled x n 19 :=
  delay h

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Double
