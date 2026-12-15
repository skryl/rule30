import Rule30.DoubleRelayFramePairEdit

/-!
All subsequent frames share their entire strict lower row. In
particular all four command pins still agree, including the pin
choosing the initial or ordinary interpretation.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Pair
open Fixed (Bits)
open Wire (At site)

def Preserved (x y : Row) (s : Int) :=
  Frame.Different x y s ∧ special x s=special y s

theorem preserve {x y : Row} {s : Int} (h : Frame.Different x y s) : Preserved x y s :=
  ⟨h,by rw [special,special,h.2.1,h.2.2 _ (by omega)]⟩

theorem complementAct (u : Task) (q : Bool) : u.act (!q)=(!u.act q) := by
  cases u with
  | bias b l => rw [Task.act,Task.act,complement,complement]
  | _ => rfl

variable {m n : Nat} {x y : Row} {q b l : Bool} {ps : List Task} {rs : List Frame.Role} {bs : Bits}

theorem allFrames (h : At m x (tape ps++Frame.deck rs) q)
    (e : At m y (tape ps++Frame.deck rs) (!q)) (i : Nat) (t : i≤ps.length+rs.length) :
    Preserved (run x (143*i)) (run y (143*i))
      (site m (tape ps++Frame.deck rs).length-99*↑i) := by
  induction ps generalizing x y q i with
  | nil =>
    rw [List.length_nil,Nat.zero_add] at t
    exact preserve (Frame.subsequent (p:=rs) h e i t)
  | cons u ps ih =>
    rw [List.length_cons] at t
    have z : tape (u::ps)++Frame.deck rs=u.record++(tape ps++Frame.deck rs) :=
      List.append_assoc _ _ _
    rw [z] at h e ⊢
    cases i with
    | zero => simpa [run] using preserve (Frame.agreement h e)
    | succ i =>
      have v := move e
      rw [complementAct] at v
      rw [Nat.mul_succ,Nat.add_comm,run_add,run_add,
        show site m (u.record++(tape ps++Frame.deck rs)).length-99*↑(i+1:Nat)=
          site m (u.record++(tape ps++Frame.deck rs)).length-99-99*↑i by omega,drift]
      exact ih (move h) v i (by omega)

theorem Payment.all (a : Payment m x q n ps bs b l) (d : Payment m y (!q) n ps bs b l)
    (i : Nat) (h : i≤span ps bs b l) :
    Preserved (run x (52+143*i)) (run y (52+143*i))
      (site m (rest ps bs b l).length-99*↑i) := by
  rw [run_add,run_add]
  exact allFrames (ps:=route ps bs b l) (rs:=Frame.suffix bs) a.charged d.charged i h

theorem Payment.reversal (a : Payment m x q n ps bs b l) (d : Payment m y (!q) n ps bs b l) :
    let z := payment q n (weight bs b l)
    let w := payment (!q) n (weight bs b l)
    z.x=w.x ∧ z.y=(advance w).y ∧ w.y=(advance z).y ∧
    z.y≠w.y ∧ code z.pc≠code w.pc ∧
    Wire.flow (rest ps bs b l) (!q)=(!Wire.flow (rest ps bs b l) q) := by
  have r := a.continuation.result
  have t := d.continuation.result
  rw [Bool.not_not] at t
  dsimp only
  rw [r,t,opposite]
  cases q <;> simp [payment,advance,Two.step,code]

end Rule30.Two.Feedback.Five.Watch.Fold.Pair
