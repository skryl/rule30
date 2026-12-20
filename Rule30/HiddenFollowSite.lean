import Rule30.HiddenFollowCompute
import Rule30.HiddenFollowSwitch

/-! One finite patch, with exteriors of lengths 2 and 26 common to
every input and every receiver distance. The alarm is the same
193-cell comparison as for the stored selector. -/
namespace Rule30.HiddenFollow.Computed
open HiddenTile HiddenTile.Relay
open HiddenTile.Turn (port shell dock report extent)
open Ruler (frame)
open Register (detector)
open Restart (base)

def start (n : Nat) : Int := port n-91
def date (n : Nat) := report n 91

theorem layout (n : Nat) : start n=10*↑n-32 ∧ date n=68*n+171 ∧
    base (extent n 91)= -272*↑n-882 := by
  unfold start port Buffer.center date report extent base Buffer.amount Buffer.duration
    Buffer.endTime Buffer.spanTime
  omega

def word (w : List Bool) := pack (w[0]?.getD false) (w[1]?.getD false)
  (w[2]?.getD false) (w[3]?.getD false) (w[4]?.getD false)

def patch (n : Nat) (w : List Bool) : Row := fun i =>
  if i<start n then shell n 91 line i else (word w).testBit (i-start n).toNat

def code (n : Nat) : Encoding where
  left := Difference.west
  right := ⟨List.ofFn (fun i : Fin 26 => (clock false 15).testBit i.val),by simp⟩
  start _ := base (extent n 91)
  data w := List.ofFn (fun i : Fin (start n+239-base (extent n 91)).toNat =>
    patch n w (base (extent n 91)+↑i.val))

def source (n : Nat) (q x y b c : Bool) := (code n).row [q,x,y,b,c]

theorem lower (n : Nat) (w : List Bool) (i : Int) (h : i<start n+239) :
    (code n).row w i=patch n w i := by
  have z := layout n
  have e : Restart.Past (patch n w) (base (extent n 91)) := by
    intro j hj
    rw [patch,if_pos (by omega)]
    exact Turn.finite n 91 line j hj
  rw [Encoding.row]
  simp only [code,List.length_ofFn]
  split
  · rename_i l
    rw [e _ l]
    have u : ∀ j, Difference.west.read j=decide (j%2=1) := by
      intro j
      simp only [Difference.west,Period.read,List.get_eq_getElem]
      by_cases g : j%2=1
      · simp [g]
      simp [show j%2=0 by omega]
    rw [u]
    by_cases g : i%2=0
    · rw [decide_eq_true g,decide_eq_true (by omega)]
    rw [decide_eq_false g,decide_eq_false (by omega)]
  rw [dif_pos (by omega)]
  simp only [List.get_eq_getElem,List.getElem_ofFn]
  rw [show base (extent n 91)+↑(i-base (extent n 91)).toNat=i by omega]

theorem upper (n : Nat) (w : List Bool) (i : Int) (h : start n+239≤i) :
    (code n).row w i=lane false 15 (i-(start n+109)) := by
  have z := layout n
  rw [Encoding.row]
  simp only [code,List.length_ofFn]
  rw [if_neg (by omega)]
  dsimp only
  rw [dif_neg (by omega)]
  simp only [lane,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  congr 1
  omega

def Live (z : Row) (n : Nat) (q x y b c : Bool) :=
  Stored z (start n) q x y b c ∧ ∀ i<start n,z i=shell n 91 line i

variable {n : Nat} {z : Row} {q x y b c : Bool}

theorem ready (n : Nat) (q x y b c : Bool) : Live (source n q x y b c) n q x y b c := by
  constructor
  · intro i l
    rw [source,lower _ _ _ (by omega),patch,if_neg (by omega),
      show (start n+↑i-start n).toNat=i by omega]
    rfl
  intro i l
  rw [source,lower _ _ _ (by omega),patch,if_pos l]

theorem Live.dock (h : Live z n q x y b c) :
    ∀ i<port n,run z 91 i=Turn.dock n i := by
  apply Restart.realized (t:=0) (d:=91) (c:=line)
  · exact h.2
  intro t l
  rw [Nat.zero_add,Int.natCast_zero,Int.sub_zero]
  exact h.1.pair _ l

theorem Live.test (h : Live z n q x y b c) (m : 180≤n) (t : Nat) :
    detector.fires (run z t) ↔ t=68*n+171 ∧ q=true ∧ select (x && y) b c=true := by
  have p := Turn.watch (n:=n) (d:=91) (c:=line) (x:=z) h.2 h.1.pair (by omega) t
  have r := h.1.history.2.2.2.2.2.2.2
  rw [start,Int.sub_add_cancel] at r
  rw [p,r,Bool.and_eq_true]
  exact and_congr_left (fun _ => by rw [← (layout n).2.1];rfl)

theorem verdict (m : 180≤n) (q x y b c : Bool) (t : Nat) :
    detector.fires (run (source n q x y b c) t) ↔
      t=68*n+171 ∧ q=true ∧ select (x && y) b c=true := (ready ..).test m t

theorem alarm (m : 180≤n) (q x y b c : Bool) :
    detector.eventually (source n q x y b c) ↔ q=true ∧ select (x && y) b c=true := by
  constructor
  · rintro ⟨t,h⟩
    exact ((verdict m q x y b c t).mp h).2
  intro h
  exact ⟨_,(verdict m q x y b c _).mpr ⟨rfl,h⟩⟩

end Rule30.HiddenFollow.Computed
