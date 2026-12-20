import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatGuardScale

/-!
An inverse preparation can be cut at a 12-tick checkpoint before
the test. The western half-line then agrees point for point with
a preparation for the remaining time. This lets an intervention be
replayed without restarting the receiver.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard
open Zero (Pending)
open Ruler (frame)
set_option maxHeartbeats 1200000
set_option maxRecDepth 3700

variable {x y : Row} {j : Int} {t T s n : Nat} {v : Bool}

theorem previous (h : Below (frame x 1) (frame y 1) j)
    (q : Agree x y j) : Below x y j := by
  have f (k : Nat) (i : Int) (l : j-↑k≤i) : x i=y i := by
    induction k generalizing i with
    | zero => exact q _ (by omega)
    | succ k ih =>
      by_cases r : j≤i
      · exact q _ r
      have z := h i (by omega)
      rw [HiddenTile.advance,HiddenTile.advance,Ruler.origin,Ruler.origin,localRule,localRule,
        ih (i+1) (by omega),ih (i+2) (by omega)] at z
      exact (by decide : ∀a b c : Bool,(a ^^ c)=(b ^^ c) → a=b) _ _ _ z
  exact fun i _=>f (j-i).toNat i (by omega)

theorem inject (h : Below (frame x t) (frame y t) j) (q : Agree x y j) : x=y := by
  induction t with
  | zero =>
    rw [Ruler.origin,Ruler.origin] at h
    funext i
    exact if r : i<j then h _ r else q _ (by omega)
  | succ t ih =>
    rw [Ruler.add,Ruler.add] at h
    exact ih (previous h (q.front t))

theorem trimmed (h : Pending x j (T+wait n v) true) (d : 12∣T)
    (a : 12∣s) (l : s≤T) (y : Row) :
    frame (Port.mount x y j T) s=Port.mount (frame x s) y j (T-s) := by
  have e : Pending (frame x s) j (T-s+wait n v) true := by
    apply Zero.Pending.wait _ a
    rw [show s+(T-s+wait n v)=T+wait n v by omega]
    exact h
  apply inject (j:=j-24) (t:=T-s)
  · rw [←Ruler.add,Nat.add_sub_of_le l]
    have g := (launched h d (Port.target j y)).2
    have p := (launched e (by omega) (Port.target j y)).2
    exact fun _ r=>(g _ r).trans (p _ r).symm
  have g : Agree (Port.mount x y j T) x (j-24) := fun _ _=>if_neg (by omega)
  intro i l
  rw [g.front _ _ l,Port.mount,Drive.board,if_neg (by omega)]

theorem cutLine {k : Nat} (l : k≤n) (x : Row) (j : Int) :
    line (line x j n) (west j k) (n-k)=line x j n := by
  have g : ∀i,i<west j k →
      Dial.initial (west j k) (ops (n-k+1)) i=Dial.initial j (ops (n+1)) i := by
    induction k generalizing j n with
    | zero => intro i _;simp [west]
    | succ k ih =>
      cases n with
      | zero => omega
      | succ n =>
        intro i r
        rw [show ops (n+1+1)=Part.op 0::ops (n+1) by rw [ops,List.replicate_succ,ops],Dial.initial,show size (.op 0)=326 by rfl]
        dsimp only
        rw [
          if_pos (by unfold west at r;omega),
          show west j (k+1)=west (j-↑(326:Nat)) k by unfold west;omega,
          Nat.succ_sub_succ_eq_sub]
        exact ih (n:=n) (by omega) _ _ (by unfold west at *;omega)
  funext i
  by_cases r : i<west j k
  · rw [line,if_pos r,line,if_pos (by unfold west at r;omega),g _ r]
  exact if_neg r

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard
