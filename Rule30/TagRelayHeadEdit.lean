import Rule30.TagRelayHeadAlarm

/-! Force the head at one contact. After the next return the entire
physical state used by the controller is again an ordinary state on
the same script. The two detector windows can straddle this edit. -/
namespace Rule30.TagRelay.Head
open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home
open Ivy.Fifo (Word)
open Serial (finalDetector)

def edited (x : Row) (k : Nat) (v : Bool) := Stock.edit x k 66987 (Stock.latch x k v)
def poked (ds : Word) (i j : Value) (k : Nat) :=
  Stock.splice (script ds) i k (mem ds j (k+1))

def Merged (x : Row) (ds : Word) (n : Nat) (i j : Value) (k : Nat) (v : Bool) :=
  Stock.Change x (script ds) n i k 66987 (Stock.latch x k v) (poked ds i j k)

def renew (i : Value) (q : Fin 3) (v : Bool) :=
  triple (if q=0 then v else Hub.first i)
    (if q=1 then v else Hub.second i) (if q=2 then v else Hub.third i)
def wordFor (i : Value) (ds : Word) := seed (Hub.first i) (Hub.second i) (Hub.third i) ds

variable {x : Row} {a b c v : Bool} {i j : Value} {ds : Word} {n k m : Nat}

theorem one (x : Row) (k : Nat) (j : Int) :
    edited x k (!Stock.pin x k) (period*k+66987) j≠run x (period*k+66987) j ↔ j=1184 := by
  rw [edited,Stock.edit,if_neg (by omega),Nat.sub_self,run]
  exact Stock.one x k j

theorem poked.after (ds : Word) (i j : Value) (l : k<m) :
    poked ds i j k m=mem ds j m := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show k+1≤m by omega)
  induction u with
  | zero => exact Stock.splice.now _ _ _ _
  | succ u ih =>
    have a := ih (by omega)
    rw [poked] at a ⊢
    rw [←Nat.add_assoc,Stock.splice.future _ _ _ _ _ (by omega),a,mem.step]

theorem Merged.returned (g : Merged x ds n i j k v) (l : k<m) (u : m≤n) :
    Stock.Ready (edited x k v (period*m)) (script ds) n m (mem ds j m) := by
  rw [←poked.after ds i j l]
  exact Stock.Change.stage g u

theorem Merged.read (g : Merged x ds n i j k v) (l : k<m) (u : m<n) :
    edited x k v (period*m+66987) 1184=Head.read ds m (mem ds j m) := by
  have q := present ((g.returned l (Nat.le_of_lt u)).round u)
  rw [edited,Stock.edit.post _ _ (by unfold period;omega)]
  exact q

theorem Merged.final (g : Merged x ds n i j k v) (h : older ds) (l : startOf ds+13≤n)
    (t : Nat) :
    finalDetector.fires (edited x k v t) ↔ t=anchor n ∧
      Halts CTS.next CTS.halted (CTS.initial program (wordFor j ds)) := by
  have e := terminal (Hub.first j) (Hub.second j) (Hub.third j) h l
  rw [pack] at e
  rw [edited,Stock.Change.finalSpatial g,poked.after _ _ _ (Stock.Change.within g),e]
  rfl

theorem Merged.spatial (g : Merged x ds n i j k v) (t : Nat) :
    detector.fires (edited x k v t) ↔
    ∃m,m≤n ∧ t=anchor m ∧ (if m≤k then mem ds i m else mem ds j m)=4 := by
  rw [edited,Stock.Change.spatial g]
  apply exists_congr
  intro m
  by_cases h : m≤k
  · rw [if_pos h,Stock.Change.old g m h];rfl
  rw [if_neg h,poked.after _ _ _ (by omega)]

theorem Merged.losses (g : Merged x ds n i j k v) (alive : ∀m,mem ds i m≠4) (t : Nat) :
    edited x k v t sensor≠run x t sensor ↔ ∃m,k<m ∧ m≤n ∧ t=mark m ∧ mem ds j m=4 := by
  have a := Stock.Change.history g
  have b := (Stock.Change.setup g).history
  rw [edited,a.compare b]
  apply exists_congr
  intro m
  have w : Stock.value (script ds) i m≠4 := alive m
  by_cases l : k<m
  · simp [poked.after _ _ _ l,w,l]
  rw [Stock.Change.old g _ (by omega)]
  simp [w,l]

theorem changedFirst (g : Stock.Ready x (script ds) n 0 i)
    (q : Fin 3) (l : q.val<n) (v : Bool) : Merged x ds n i (renew i q v) q.val v := by
  have b := g.changedToggle l (boot ds q.isLt) v
  have e : mem ds (renew i q v) (q.val+1)=Hub.shift (mem ds i q.val) v := by
    clear b g l
    rw [mem.step,boot ds q.isLt]
    have r : q=0 ∨ q=1 ∨ q=2 := (by decide : ∀w : Fin 3,w=0 ∨ w=1 ∨ w=2) _
    rw [←pack i]
    rcases r with rfl|rfl|rfl
    · change Toggle.next Hub.first (renew (triple (Hub.first i) (Hub.second i) (Hub.third i)) 0 v)=
        Hub.shift (triple (Hub.first i) (Hub.second i) (Hub.third i)) v
      revert i v;decide +kernel
    · change Toggle.next Hub.first (mem ds (renew _ 1 v) 1)=Hub.shift (mem ds (triple _ _ _) 1) v
      rw [renew,mem.one,mem.one]
      revert i v;decide +kernel
    change Toggle.next Hub.first (mem ds (renew _ 2 v) 2)=Hub.shift (mem ds (triple _ _ _) 2) v
    rw [renew,mem.two,mem.two]
    revert i v;decide +kernel
  rw [Merged,poked,e]
  exact b

end Rule30.TagRelay.Head
