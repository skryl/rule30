import Rule30.HiddenFollowRecord
import Rule30.HiddenTileTurnDock

/-!
Attach a common receiver to the literal 80-cell address and
data circuit. Its finite western installation is computed from the
common boundary pairs alone. No address or data is supplied to that
installation. The detector is always on, including on a missed query.
-/
namespace Rule30.HiddenFollow
open HiddenTile HiddenTile.Relay
open HiddenTile.Turn (port shell report extent)
open Register (detector)
open Restart (base)

def origin (n : Nat) : Int := port n-62
def answer (n : Nat) := report n 62

theorem times (n : Nat) : origin n=10*↑n-3 ∧ answer n=68*n+142 := by
  unfold origin port Buffer.center answer report Buffer.endTime Buffer.spanTime
  omega

def Prepared (x : Row) (n : Nat) (q a b c : Bool) :=
  Record x (origin n) q a b c ∧ ∀ i<origin n, x i=shell n 62 tone i

variable {x : Row} {n : Nat} {q a b c : Bool}

theorem Prepared.correct (h : Prepared x n q a b c) (m : 149≤n) (t : Nat) :
    detector.fires (run x t) ↔ t=answer n ∧ (q && select a b c)=true := by
  have p := Turn.watch (n:=n) (d:=62) (c:=tone) (x:=x) h.2 h.1.pair (by omega) t
  have u := h.1.cells.2.2.2.2.2
  rw [origin,Int.sub_add_cancel] at u
  rwa [u] at p

def data (w : List Bool) := bits (w[0]?.getD false) (w[1]?.getD false)
  (w[2]?.getD false) (w[3]?.getD false)

def board (n : Nat) (w : List Bool) : Row := fun i =>
  if i<origin n then shell n 62 tone i else (data w).testBit (i-origin n).toNat

def code (n : Nat) := Restart.install (fun _ => extent n 62) (fun _ => origin n+159) (board n)
def input (n : Nat) (q a b c : Bool) := (code n).row [q,a,b,c]

theorem aboard (n : Nat) (w : List Bool) (i : Int) (l : i<origin n+159) :
    (code n).row w i=board n w i := by
  apply Restart.installed (size:=fun _ => extent n 62) (endAt:=fun _ => origin n+159)
    (row:=board n) _ i l
  intro j hj
  rw [board,if_pos (by unfold base at hj;have := (times n).1;omega)]
  exact Turn.finite n 62 tone j hj

theorem installed (n : Nat) (q a b c : Bool) : Prepared (input n q a b c) n q a b c := by
  constructor
  · intro i l
    rw [input,aboard _ _ _ (by omega),board,if_neg (by omega),
      show (origin n+↑i-origin n).toNat=i by omega]
    rfl
  intro i l
  rw [input,aboard _ _ _ (by omega),board,if_pos l]

theorem east (n : Nat) (w : List Bool) (i : Int) (h : origin n+159≤i) :
    (code n).row w i=Station.code.right.read (i-(origin n+159)).toNat := by
  apply Register.abovePatch
  · exact h
  change 0≤origin n+159
  have := (times n).1
  omega

theorem allTimes (m : 149≤n) (q a b c : Bool) (t : Nat) :
    detector.fires (run (input n q a b c) t) ↔ t=68*n+142 ∧ q=true ∧
      (if a then c else b)=true := by
  rw [(installed n q a b c).correct m,(times n).2,Bool.and_eq_true]
  rfl

theorem alarm (m : 149≤n) (q a b c : Bool) :
    detector.eventually (input n q a b c) ↔ q=true ∧ select a b c=true := by
  constructor
  · rintro ⟨t,h⟩
    exact ((allTimes m q a b c t).mp h).2
  intro l
  exact ⟨_,(allTimes m q a b c _).mpr ⟨rfl,l⟩⟩

theorem path (m : 149≤n) (q a b c : Bool) :
    let y := input n q a b c
    let j := origin n
    detector.eventually y ↔ y (j+76)=true ∧
      (if run y 1 (j+81) then run y 36 (j+52) else run y 10 (j+58))=false := by
  dsimp only
  obtain ⟨r,s,u,v,_⟩ := (installed n q a b c).1.cells
  rw [alarm m,r,s,u,v]
  cases a <;> simp [select]

end Rule30.HiddenFollow
