import Rule30.CompassBellCrestTempoFieldWire

/-!
Choose a round, independently of the data. A fixed western word
followed by the unchanged input and a blank right tail reports
the control at the end of this round. The receiver looks for
six consecutive zeros at the same six sites on every tick.
-/
namespace Rule30.HiddenTile.Difference.Pivot.Tempo.Field.Exit
open Restart (Bits)
open Port (port center extent contact)
open Buffer (spanTime)

def site (k : Nat) := origin (margin k) k
def base (k : Nat) := Restart.base (extent (margin k) (8*k))
def date (k : Nat) := contact (margin k) (8*k)+20
def stock (k : Nat) : Bits :=
  List.ofFn fun i : Fin (site k-base k).toNat => chain (margin k) k (base k+↑i.val)

def install (u : Bits) (b : Int) : Encoding where
  left := Difference.west
  right := ⟨[false],by decide⟩
  start _ := b
  data w := u++w

def code (k : Nat) := install (stock k) (base k)

theorem bounds (k : Nat) :
    site k=853+91*↑k ∧ date k=5529+620*k ∧
      base k= -22070-2480*↑k ∧ (stock k).length=22923+2571*k := by
  simp only [stock,List.length_ofFn]
  unfold site origin port center date base extent contact margin spanTime Restart.base
  omega

theorem length (k : Nat) : (stock k).length=(site k-base k).toNat := List.length_ofFn

theorem left (k : Nat) (w : Bits) : Shell ((code k).row w) (margin k) k := by
  intro i hi
  change i<site k at hi
  rw [Encoding.row]
  dsimp only [code,install]
  split
  · rename_i l
    rw [outer _ _ _ l]
    have e : ∀j,Difference.west.read j=decide (j%2=1) := by
      intro j
      simp only [Difference.west,Period.read,List.get_eq_getElem]
      by_cases g : j%2=1
      · simp [g]
      simp [show j%2=0 by omega]
    rw [e]
    unfold base Restart.base at *
    by_cases g : i%2=0
    · rw [decide_eq_true g,decide_eq_true (by omega)]
    rw [decide_eq_false g,decide_eq_false (by omega)]
  have f := length k
  split
  · simp only [List.get_eq_getElem,List.getElem_append_left (by omega :
      (i-base k).toNat<(stock k).length)]
    simp only [stock,List.getElem_ofFn]
    rw [show base k+↑(i-base k).toNat=i by omega]
  rename_i neg
  rw [List.length_append] at neg
  omega

theorem append (u w : Bits) (q i : Nat) (h : q<(u++w).length) (e : q=u.length+i) :
    (u++w)[q]=w[i]?.getD false := by
  rw [List.length_append] at h
  rw [List.getElem_append_right (by omega),List.getElem?_eq_getElem (by omega : i<w.length)]
  simp only [Option.getD_some,show q-u.length=i by omega]

theorem rawWord (u w : Bits) (b p : Int) (lo : b≤p) (f : u.length=(p-b).toNat)
    (i : Nat) : (install u b).row w (p+↑i)=w[i]?.getD false := by
  rw [Encoding.row]
  dsimp only [install]
  rw [if_neg (by omega)]
  split
  · simp only [List.get_eq_getElem]
    rename_i h
    exact append u w (p+↑i-b).toNat i h (by omega)
  rename_i h
  rw [List.length_append] at h
  rw [List.getElem?_eq_none (by omega)]
  simp [Period.read]

theorem right (k : Nat) (w : Bits) (i : Nat) :
    (code k).row w (site k+↑i)=w[i]?.getD false :=
  rawWord (stock k) w (base k) (site k) (by have := bounds k;omega) (length k) i

theorem initial (k : Nat) (w : Bits) :
    Trace ((code k).row w) (margin k) k (Field.code.row w) 0 := by
  refine ⟨left k w,Field.start w,?_⟩
  intro i hi
  rw [Int.zero_add,show i=↑i.toNat by omega]
  exact (right _ _ _).trans (raw w _).symm

theorem follows (k d : Nat) (w : Bits) (h : d≤k) :
    Trace (run ((code k).row w) (8*d)) (margin k) (k-d)
      (run (Field.code.row w) (8*d)) (-↑d) := by
  have f := initial k w
  have g := across (k:=k-d) d (n:=margin k) (x:=(code k).row w) (z:=Field.code.row w)
    (p:=0) (by rwa [Nat.add_sub_of_le h])
  rwa [Int.zero_sub] at g

def report (k : Nat) (w : Bits) :=
  run (Field.code.row w) (8*k) (-↑k+1)

theorem correct (k : Nat) (w : Bits) (l : 0<k) :
    Outcome ((code k).row w) 0 (report k w) (date k) := by
  have a := follows k k w (Nat.le_refl _)
  rw [Nat.sub_self] at a
  have z := a.2.2 1 (by decide)
  rw [endPoint,Int.sub_add_cancel] at z
  rw [report,←z,date]
  apply alarm a.1 _ (by unfold margin;omega)
  have b := (follows k (k-1) w (by omega)).1
  rw [show k-(k-1)=0+1 by omega] at b
  have f := b.low
  rwa [←run_add,show 8*(k-1)+8=8*k by omega] at f

theorem eventually (k : Nat) (w : Bits) (l : 0<k) :
    detector.eventually ((code k).row w) ↔ report k w=true := outcome (correct k w l)

end Rule30.HiddenTile.Difference.Pivot.Tempo.Field.Exit
