import Rule30.ForwardLoomBalanceFinal

/-! The absence of an on-time pulse leaves the high edge set.
A gap of zeros returns that bit at speed one, then a single
western one inverts it into the detector's final bit. -/
namespace Rule30.ForwardLoom.Balance
open HiddenTile
open Scale (detector mark)
open Ruler (frame)

def back : Row := fun i =>
  if i< -612 then Restart.under (fun _ => 1) 0 612 finalRow i
  else decide (i= -612)

def Open (x : Row) := ∀ i<612,x i=back i

namespace Open
variable {x : Row}

theorem inside (h : Open x) {t : Nat} {i : Int} (l : -612+↑t<i) (u : i<612-↑t) :
    run x t i=false := by
  induction t generalizing i with
  | zero =>
    rw [run,h _ (by omega),back,if_neg (by omega),decide_eq_false (by omega)]
  | succ t ih =>
    rw [run,Rule30.step,ih (by omega) (by omega),ih (by omega) (by omega),
      ih (by omega) (by omega)]
    rfl

theorem margins (h : Open x) (t : Nat) (u : t<612) :
    run x t (-612+↑t)=true ∧ run x t (612-↑t)=x 612 := by
  induction t with
  | zero =>
    simp only [run,Int.natCast_zero,Int.add_zero,Int.sub_zero,and_true]
    rw [h _ (by decide),back,if_neg (by decide),decide_eq_true rfl]
  | succ t ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    rw [run,Rule30.step,Rule30.step,show (-612:Int)+↑(t+1:Nat)-1= -612+↑t by omega,
      show (612:Int)-↑(t+1:Nat)+1=612-↑t by omega,a,b,
      h.inside (by omega) (by omega),h.inside (by omega) (by omega),
      h.inside (by omega) (by omega),h.inside (by omega) (by omega)]
    cases x 612 <;> exact ⟨rfl,rfl⟩

theorem finish (h : Open x) : Finish (run x 612) := by
  have g : Finish (run x (0+612)) := by
    apply Restart.realized (c:=fun _ => 1)
    · intro i hi
      rw [run,h _ (by omega),back,if_pos (by omega)]
    intro t ht i hi
    rw [Nat.zero_add,frame]
    by_cases v : i=0
    · rw [v,show (0:Int)-↑(612:Nat)-↑(0:Nat)+↑(0:Nat)+↑t= -612+↑t by omega]
      exact (h.margins _ ht).1
    rw [show i=1 by omega,h.inside (t:=t) (by omega) (by omega)]
    rfl
  exact g

theorem bit (h : Open x) : run x 612 0=(!x 612) := by
  obtain ⟨a,b⟩ := h.margins 611 (by decide)
  change run x 611 (-1)=true at a
  change run x 611 1=x 612 at b
  rw [show 612=611+1 from rfl,run,Rule30.step,
    show (0:Int)-1= -1 by decide,show (0:Int)+1=1 by decide,a,b,
    h.inside (by decide) (by decide)]
  cases x 612 <;> rfl

theorem prior (h : Open x) {t : Nat} (e : t<612) : ¬detector.fires (run x t) := by
  by_cases g : 612≤t+23
  · exact h.finish.earlier e g
  intro z
  have a := (Scale.fires x t).mp z 60 (by decide)
  rw [frame,h.inside (t:=t) (by omega) (by omega),show mark.testBit 60=true by decide] at a
  contradiction

theorem exact (h : Open x) (t : Nat) :
    detector.fires (run x t) ↔ t=612 ∧ x 612=true := by
  by_cases v : t=612
  · rw [v,h.finish.contact,h.bit]
    simp
  by_cases e : t<612
  · simp [h.prior e,v]
  have w := h.finish.later (t:=t-612) (by omega)
  rw [←run_add,Nat.add_sub_of_le (by omega : 612≤t)] at w
  simp [w,v]

end Open
end Rule30.ForwardLoom.Balance
