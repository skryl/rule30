import Rule30.GridRevisitPhaseDelaySweep

/-!
An unselected memory slot can be assigned independently at the
moment the pulse rewrites it. The comparison is an equality of
entire infinite rows, so all later consequences follow under
ordinary Rule 30. There is no intervention in the sweep itself.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Delay.Dynamic
open HiddenFollow
open HiddenFollow.Phase.Unary (Program)
open HiddenTile (advance)
open HiddenTile.Relay (put)
open Ruler (frame)
open Pair (Bits Initial Quiet replace)

variable {x y : Row} {j : Int} {f g : Bits} {k i t : Nat}

private theorem equal_below (a : ∀i,i<j → x i=y i) (u : Quiet x j t) (v : Quiet y j t) :
    ∀i,i<j → frame x t i=frame y t i := by
  induction t with
  | zero => rw [Ruler.origin,Ruler.origin];exact a
  | succ t ih =>
    have h := ih (fun i l => u i (by omega)) (fun i l => v i (by omega))
    have e (i : Int) (l : i<j+2) : frame x t i=frame y t i := by
      by_cases r : i<j
      · exact h i r
      rw [show i=j+↑(i-j).toNat by omega,u t (by omega) _ (by omega),
        v t (by omega) _ (by omega)]
    intro i r
    rw [HiddenTile.advance,HiddenTile.advance,e i (by omega),e (i+1) (by omega),e (i+2) (by omega)]

theorem reference (h : Initial f g k) (l : i<k) (g0 : g i=false) (d : Bool) :
    Initial (replace f i d) g k := by
  constructor
  · rw [replace,if_neg (by omega)]
    exact h.1
  intro m y
  rw [replace]
  split
  · rename_i e
    rw [e,g0,Bool.and_false]
  exact h.2 m y

theorem apart (f g : Bits) (v : Program) (i : Nat) (d : Bool) (p : Int)
    (l : p≠baseRay i+180) (u : p≠baseRay i+181) :
    row (replace f i d) g v p=row f g v p := by
  rw [row,row,Pair.Converter.install,Pair.Converter.install,updated]
  split
  · rfl
  split
  · rfl
  unfold baseRay at l u
  exact Pair.remote _ _ _ _ _ _ (by unfold Pair.home;omega) (by unfold Pair.home;omega)

theorem calm (h : Initial f g k) (v : Program) (l : i<k) :
    Quiet (row f g v) (baseRay i) (2+waitFor (k-i)) := by
  have w := wave h v (73*i) (73*(k-i)) (by omega)
  rw [show (16171:Int)+Pair.home (73*i)=baseRay i by unfold baseRay Pair.home;omega] at w
  exact fun t e => w.1 t (by unfold waitFor at e;unfold Pair.mark;omega)

private theorem fixed_writes (a d : Bool) : ∀j : Fin 181,
    (Touch.written a false).testBit j.val=(Touch.written d false).testBit j.val := by
  cases a <;> cases d <;> decide +kernel

theorem same_except (h : Initial f g k) (v : Program) (l : i<k) (g0 : g i=false)
    (d : Bool) (p : Int) (m : p≠baseRay i+181) :
    frame (row (replace f i d) g v) (2+waitFor (k-i)) p=
    frame (row f g v) (2+waitFor (k-i)) p := by
  have e := reference h l g0 d
  by_cases y : p<baseRay i
  · exact equal_below (fun j r => apart f g v i d j (by omega) (by omega))
      (calm e v l) (calm h v l) _ y
  by_cases z : baseRay i+182≤p
  · exact Ruler.same (fun j (r : baseRay i+182≤j) =>
      apart f g v i d j (by omega) (by omega)) _ p z
  let n := (p-baseRay i).toNat
  have u : n<181 := by unfold n;omega
  rw [show p=baseRay i+↑n by unfold n;omega,active_pin e v l _ (by omega),
    active_pin h v l _ (by omega),g0]
  exact fixed_writes _ _ ⟨n,u⟩

theorem rewrite_edit (h : Initial f g k) (v : Program) (l : i<k) (g0 : g i=false) (d : Bool) :
    put (run (board f g v) (waitFor (k-i))) (atPin k i) (!d)=
      run (board (replace f i d) g v) (waitFor (k-i)) := by
  funext j
  by_cases e : j=atPin k i
  · rw [put,if_pos e,e,(sweep (reference h l g0 d) v l).2.1,replace,if_pos rfl]
  rw [put,if_neg e,board,board,←run_add,←run_add]
  symm
  have t := same_except h v l g0 d (j-↑(2+waitFor (k-i):Nat)) (by
    unfold atPin pin at e
    rw [Pair.location] at e
    unfold baseRay
    omega)
  rwa [frame,frame,Int.sub_add_cancel] at t

end Rule30.Grid.Revisit.PhaseCounter.Delay.Dynamic
