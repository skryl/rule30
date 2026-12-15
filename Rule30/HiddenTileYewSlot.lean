import Rule30.HiddenTileYewShort

/-! A practical receiver. One 14-bit lookup card at either
first arrival. The subsequent gate reads it in seven ticks. -/
namespace Rule30.HiddenTile.Yew.Short
open Ruler (frame)
open Difference.Pivot.Port (Card paint checked)
open Pace (roll)

variable {x y : Row} {c : Card} {b : Bool} {n : Nat}

theorem resume (c : Card) (y : Row) :
    ∀i≥ -14,frame (closed (paint 0 c y)) 12928 i=closed (paint 0 c y) i := by
  intro i l
  by_cases e : -1≤i
  · exact closed.clock _ 0 (n:=125) (by decide) i (by omega)
  have z := (move c y 12928).1 (i+14).toNat (by omega)
  rw [show (-14:Int)+↑(i+14).toNat=i by omega,returns] at z
  rw [z,closed,if_pos (by omega),paint,if_neg (by omega),show i-(0-14)=i+14 by omega]

theorem block (c : Card) (y : Row) (h : 128 ∣ n+3) :
    ∀i≥ -14,frame (closed (paint 0 c y)) (wait n) i=closed (paint 0 c y) i := by
  obtain ⟨m,e⟩ := h
  rw [wait,e,←Nat.mul_assoc]
  clear e
  induction m with
  | zero => simp [Ruler.origin]
  | succ m ih =>
    intro i l
    rw [Nat.mul_succ,Ruler.add]
    exact (Ruler.same ih _ _ l).trans (resume _ _ _ l)

theorem packet (g : Armed x b n 13 (paint 0 c y)) (h : 128 ∣ n+3) :
    Strip (dock x n b) (-14) 14 c.bits := by
  intro i l
  by_cases e : i=13
  · rw [e,show (-14:Int)+↑(13:Nat)= -1 by omega,g.arrive.2.1]
    obtain ⟨a,d⟩ := c
    cases a <;> cases d <;> decide
  rw [g.memo (by omega) (by omega)]
  have f : frame (closed (paint 0 c y)) (pause n b) (-14+↑i)=
      closed (paint 0 c y) (-14+↑i) := by
    cases b
    · exact block c y h _ (by omega)
    rw [pause,if_pos rfl,Ruler.origin]
  rw [f,closed,if_pos (by omega),paint,if_neg (by omega),
    show (-14+↑i-(0-14):Int).toNat=i by omega]

theorem choice (g : Armed x b n 13 (paint 0 c y)) (h : 128 ∣ n+3) :
    run (dock x n b) 7 (-7)=c.use (!b) := by
  let z := dock x n b
  have s : Strip z 0 1 (!b).toNat := by
    intro i l
    unfold z
    rw [show i=0 by omega,Int.natCast_zero,Int.add_zero,g.arrive.1]
    cases b <;> decide
  have z0 : Strip z (-14) 15 (c.input (!b)) :=
    Pace.join (j:=0) (l:=14) (packet g h) s (checked c (!b)).1
  have p (t : Nat) : Strip (frame z t) (-14) (15-2*t) (roll (c.input (!b)) t) := by
    induction t with
    | zero => rw [Ruler.origin];exact z0
    | succ t ih => rw [roll,show 15-2*(t+1)=15-2*t-2 by omega];exact ih.next
  have l := p 7 0 (by decide)
  rw [frame,show (-14:Int)+↑(0:Nat)+↑(7:Nat)= -7 by omega,(checked c _).2.2.2.2] at l
  exact l

end Rule30.HiddenTile.Yew.Short
