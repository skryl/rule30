import Rule30.HiddenSparkResult

/-!
Place an arbitrary new continuation to the east of a launch cell.
The two sites through which it can affect the west are the same
at all 17 phases, for every continuation. Thus the entire computation
west of this cut is preserved, with no bound on the observation time.
-/
namespace Rule30.HiddenIndex
open HiddenTile HiddenTile.Relay HiddenSpark
open Ruler (frame)

def join (w : Data) (a b : Bool) (u : Int → Bool) : Row :=
  fun i => if i<140 then seed w a b i else braid u 0 i

variable {w : Data} {a b : Bool} {u : Int → Bool}

theorem east (t : Nat) (i : Int) (h : 140≤i) :
    frame (join w a b u) t i=braid u t i := by
  rw [← idle]
  exact Ruler.same (a:=140) (fun j l => if_neg (by omega)) t _ h

theorem pins : ∀ a b, ∀ t : Fin 17, ∀ j : Fin 2,
    (orbit a t.val).testBit (10+j.val)=(orbit b t.val).testBit (10+j.val) := by
  decide +kernel

theorem west (t : Nat) (i : Int) (h : i<142) :
    frame (join w a b u) t i=frame (seed w a b) t i := by
  induction t generalizing i with
  | zero =>
    rw [Ruler.origin,Ruler.origin]
    by_cases r : i<140
    · exact if_pos r
    rw [join,if_neg r,untouched w a b _ (by omega),braid,braid,lane,lane,
      show (i%26).toNat=10+(i-140).toNat by omega]
    exact pins _ _ ⟨0,by decide⟩ ⟨(i-140).toNat,by omega⟩
  | succ t ih =>
    by_cases r : i<140
    · rw [advance,advance,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    rw [east _ _ (by omega),right _ _ _ _ _ (by omega),braid,braid,lane,lane,
      show (i%26).toNat=10+(i-140).toNat by omega]
    exact pins _ _ ⟨(t+1)%17,by omega⟩ ⟨(i-140).toNat,by omega⟩

theorem fixed {t : Nat} (m : Nat) (i : Int) (h : i≤8) :
    run (move m (join w a b u)) t i=run (input m w a b) t i := by
  rw [input,moved,moved]
  have e := west (w:=w) (a:=a) (b:=b) (u:=u) t (i-10*↑m-↑t) (by omega)
  rwa [frame,frame,Int.sub_add_cancel] at e

theorem alarm (m t : Nat) :
    hit (run (move m (join w a b u)) t) ↔ hit (run (input m w a b) t) := by
  constructor <;> intro g i l <;> have h := g i l
  · rwa [fixed _ _ (by omega)] at h
  rw [fixed _ _ (by omega)]
  exact h

theorem rest (h : (a && b)=false) (n : Nat) :
    frame (join w a b u) (17*n)=join w a b u := by
  funext i
  by_cases l : i<140
  · rw [west _ _ (by omega),sleep _ h,join,if_pos l]
  rw [east _ _ (by omega),←idle,repeats,join,if_neg l]

theorem grows (w : Data) (u : Int → Bool) (i : Nat) :
    Digit (join w true true u) (period i) (address w i) := by
  have d := (protectedBit w i).edge
  have e := location w i
  refine ⟨?_,?_⟩
  · rw [west _ _ (by omega),join,if_pos (by omega)]
    exact d.1
  intro j l
  by_cases r : j<140
  · rw [west _ _ (by omega),join,if_pos r]
    exact d.2 _ l
  rw [east _ _ (by omega),← idle,
    show period i=17*(4*2^i) by rw [← Nat.mul_assoc];rfl,repeats,join,if_neg r]

end Rule30.HiddenIndex
