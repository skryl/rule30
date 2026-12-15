import Rule30.ForwardLoomBeacon

/-! The two end positions are read from moving strips on actual
Rule 30 runs. The ordinary medium supplies its own writer, raw
rule bit and entire empty successor. -/
namespace Rule30.ForwardLoom.Beacon
open HiddenTile
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Fast (Clock precision)
open Ruler (frame)
open Watched.Control.Motion.Vault.Ray (walk)
open Birch (Reads)

variable {x : Row} {t i j k m n : Nat} {s : Job} {w : Word}

theorem front (h : Window x s) (l : i+2*t<244) (r : start s≤i) :
    frame x t (0+↑i)=(walk (image s) t).testBit i := by
  induction t generalizing i with
  | zero => rw [Ruler.origin,walk,h _ (by omega) (by omega)]
  | succ t ih =>
    rw [advance,walk,Watched.Control.Motion.Vault.Ray.hop_bit,ih (by omega) (by omega),
      show (0:Int)+↑i+1=0+↑(i+1) by omega,show (0:Int)+↑i+2=0+↑(i+2) by omega,
      ih (by omega) (by omega),ih (by omega) (by omega)]

theorem Window.table (h : Window x s) (l : n≤49)
    (q : (walk (image s) (2*n+1)).testBit 41=true) :
    reader.table 1 (frame x (2*n))=[true] := by
  change [frame (frame x (2*n)) 1 (0+↑(41:Nat))]=[true]
  rw [←Ruler.add,front h (by omega) (by have := short s;omega),q]

theorem Window.agree (h : Window x s) (l : n≤49)
    (d : start s≤k+1)
    (a : reader.tap (precision j w)=↑k)
    (e : ((walk (image s) (2*n))>>>(k+1))%2^(40-k)=((walk header (2*m))>>>(k+1))%2^(40-k))
    (i : Int) (p : reader.tap (precision j w)<i) (q : i≤reader.d) :
    frame x (2*n) i=reader.row m i := by
  change i≤40 at q
  rw [a] at p
  have f := congrArg (fun z : Nat => z.testBit ((i.toNat-(k+1)))) e
  simp only [Nat.testBit_mod_two_pow,decide_eq_true (show i.toNat-(k+1)<40-k by omega),
    Bool.true_and,Nat.testBit_shiftRight,show k+1+(i.toNat-(k+1))=i.toNat by omega] at f
  rw [show i=0+↑i.toNat by omega,front h (by omega) (by have := short s;omega),f]
  exact (top.run (2*m) i.toNat).symm

theorem Window.reads (h : Window x s) (l : n≤49) (r : reader.E+m=launch j w)
    (d : start s≤k+1)
    (a : reader.tap (precision j w)=↑k)
    (e : ((walk (image s) (2*n))>>>(k+1))%2^(40-k)=((walk header (2*m))>>>(k+1))%2^(40-k))
    (q : (walk (image s) (2*n+1)).testBit 41=true) : Reads reader x n j w := by
  refine ⟨?_,h.table l q⟩
  have p := (reader.parsed r j w).mpr ⟨rfl,rfl⟩
  rw [Clock.parse,Clock.check,reader.band] at p ⊢
  intro i u v
  exact (h.agree l d a e i u v).trans (p i u v)

def delay (s : Bool) := if s then 49 else 3
def child (s : Bool) : Word := if s then [true] else []

theorem Window.writer (h : Window x s) : Reads reader x 0 0 [bit s] := by
  refine h.reads (m:=if bit s then 2 else 0) (k:=22) (by decide) ?_
    (short s) tap6 ?_ ?_
  all_goals cases s with
  | none => decide +kernel
  | some v => cases v <;> decide +kernel

theorem Window.child (h : Window x s) :
    Reads reader x (delay (bit s)) 3 (child (bit s)) := by
  cases s with
  | none =>
    exact h.reads (m:=3) (k:=22) (by decide) rfl (by decide) tap6
      (by decide +kernel) (by decide)
  | some v =>
    cases v
    · exact h.reads (m:=3) (k:=22) (by decide) rfl (by decide) tap6
        (by decide +kernel) (by decide)
    exact h.reads (m:=51) (k:=15) (by decide) rfl (by decide) tap9
      (by decide +kernel) (by decide +kernel)

end Rule30.ForwardLoom.Beacon
