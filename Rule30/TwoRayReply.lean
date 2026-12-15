import Rule30.TwoRaySeparate

/-!
Isolate the one physical branch cell after 14 ticks. At that time the
site is 5 in the moving frame, site 19 in the launch frame. Either
value with every other cell untouched leaves a calibrated board.
-/
namespace Rule30.Two.Ray.Field
open Arithmetic Ruler
open Transit.Post (marker ray rays)
variable {m : Nat}

def Board.reply (s : Board) (v : Bool) : Board :=
  ⟨fun j => if j=5 then v else frame s.row 14 j,s.width+28⟩

theorem Board.result (s : Board) : frame s.row 14 5=answer s.row := rfl

theorem Board.reply_at (s : Board) (v : Bool) : (s.reply v).row 5=v := by
  simp [reply]

theorem Board.normal (s : Board) : s.reply (answer s.row)=s.after 14 := by
  rw [← s.result]
  unfold reply after
  congr 1
  funext j
  split <;> simp_all

theorem Board.one (s : Board) (i : Int) :
    (s.reply (!answer s.row)).row i≠frame s.row 14 i ↔ i=5 := by
  by_cases h : i=5
  · rw [h,reply_at,result]
    simp
  simp [reply,h]

variable {s : Board} {p : Table m} {c : State m}

theorem Calibrated.reply (h : Calibrated s) (v : Bool) : Calibrated (s.reply v) := by
  obtain ⟨a,e⟩ := (h.after 14).head
  obtain ⟨l,b,c⟩ := h.endAt
  have lo : l≤14 := Int.le_of_not_gt (fun u => Bool.noConfusion (c.1.symm.trans (h.empty _ u)))
  constructor
  · by_cases g : v=answer s.row
    · rw [g,s.normal]
      exact ⟨a,e⟩
    refine ⟨a+1*2^5,fun j u => ?_⟩
    have r := Transit.Post.rays.shift 5 a
    rw [positions.2.2] at r
    by_cases m : j=5
    · have k : bank a 5=answer s.row := (e 5 (by decide)).symm.trans s.result
      have f : bank (a+1*2^5) 5≠answer s.row := k ▸ r.1
      rw [m,s.reply_at]
      exact (show ∀ x y z : Bool, x≠z → y≠z → x=y by decide) _ _ _ g f
    change (if j=5 then v else frame s.row 14 j)=_
    rw [if_neg m]
    exact (e _ u).trans (r.2 _ (by omega)).symm
  have u := marked c 14
  refine ⟨l-2*↑(14:Nat),by simp only [Board.reply];omega,?_,?_⟩
  · change (if l-2*↑(14:Nat)=5 then v else _)=_
    rw [if_neg (by omega)]
    exact u.1
  intro j a
  change (if j=5 then v else _)=_
  rw [if_neg (by omega)]
  exact u.2 _ a

theorem Ready.reserved (h : Ready s p c) : s.row 5=false := by
  have a : s.read 5=false := h.read 5 (by unfold size;omega)
  obtain ⟨t,e⟩ := h.head
  rw [h.low _ e 5 (by decide),raw,positions.2.2] at a
  exact (e _ (by decide)).trans a

end Rule30.Two.Ray.Field
