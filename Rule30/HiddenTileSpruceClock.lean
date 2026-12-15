import Rule30.HiddenTileSprucePulse

/-! One clock serves both inputs. The physical comparison band
and raw table of each launch come from the live moving strip. -/
namespace Rule30.HiddenTile.Spruce
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Fast (Clock precision)
open Ruler (frame)
open Watched.Control.Motion.Vault.Ray (walk)
open Birch (Reads)
open Mast (row inspect)

def header := 0x3dac4126f
theorem top : Fast.Top (row header) 0 header := by
  intro i
  rw [row,if_neg (by omega),show ((0:Int)+↑i).toNat=i by omega]

def reader : Clock where
  x := row header
  d := 32
  P := 2
  E := 5
  H := top.returns (k:=32) (by decide)
  B j := (32-inspect (2*2^j)).toNat
  L j := by
    have e : inspect (2*2^j)≤0 := by unfold inspect;omega
    rw [show 32-↑(32-inspect (2*2^j)).toNat=inspect (2*2^j) by omega]
    exact Mast.changed (row.western _) _

theorem tap1 : reader.tap 1=29 := by
  apply reader.locate (top.higher 29)
  rw [show reader.P=2 from rfl]
  decide

theorem tap4 : reader.tap 4=24 := by
  apply reader.locate (top.higher 24)
  rw [show reader.P=2 from rfl]
  decide +kernel

theorem tap6 : reader.tap 6=20 := by
  apply reader.locate (top.higher 20)
  rw [show reader.P=2 from rfl]
  decide +kernel

set_option maxRecDepth 5000 in
theorem tap9 : reader.tap 9=13 := by
  apply reader.locate (top.higher 13)
  rw [show reader.P=2 from rfl]
  decide +kernel

variable {x : Row} {z t i j k m n : Nat} {s : Bool} {w : Word}

theorem front (h : Strip x 0 232 z) (l : i+2*t<232) :
    frame x t (0+↑i)=(walk z t).testBit i := by
  induction t generalizing i with
  | zero => rw [Ruler.origin,walk,h _ (by omega)]
  | succ t ih =>
    rw [advance,walk,Watched.Control.Motion.Vault.Ray.hop_bit,ih (by omega),
      show (0:Int)+↑i+1=0+↑(i+1) by omega,show (0:Int)+↑i+2=0+↑(i+2) by omega,
      ih (by omega),ih (by omega)]

theorem Window.table (h : Window x s) (l : n≤49)
    (q : (walk (image s) (2*n+1)).testBit 33=true) :
    reader.table 1 (frame x (2*n))=[true] := by
  change [frame (frame x (2*n)) 1 (0+↑(33:Nat))]=[true]
  rw [←Ruler.add,front h (by omega),q]

theorem Window.agree (h : Window x s) (l : n≤49)
    (a : reader.tap (precision j w)=↑k)
    (e : ((walk (image s) (2*n))>>>(k+1))%2^(32-k)=((walk header (2*m))>>>(k+1))%2^(32-k))
    (i : Int) (p : reader.tap (precision j w)<i) (q : i≤reader.d) :
    frame x (2*n) i=reader.row m i := by
  change i≤32 at q
  rw [a] at p
  have f := congrArg (fun z : Nat => z.testBit ((i.toNat-(k+1)))) e
  simp only [Nat.testBit_mod_two_pow,decide_eq_true (show i.toNat-(k+1)<32-k by omega),
    Bool.true_and,Nat.testBit_shiftRight,show k+1+(i.toNat-(k+1))=i.toNat by omega] at f
  rw [show i=0+↑i.toNat by omega,front h (by omega),f]
  exact (top.run (2*m) i.toNat).symm

theorem Window.reads (h : Window x s) (l : n≤49) (r : reader.E+m=launch j w)
    (a : reader.tap (precision j w)=↑k)
    (e : ((walk (image s) (2*n))>>>(k+1))%2^(32-k)=((walk header (2*m))>>>(k+1))%2^(32-k))
    (q : (walk (image s) (2*n+1)).testBit 33=true) : Reads reader x n j w := by
  refine ⟨?_,h.table l q⟩
  have p := (reader.parsed r j w).mpr ⟨rfl,rfl⟩
  rw [Clock.parse,Clock.check,reader.band] at p ⊢
  intro i u v
  exact (h.agree l a e i u v).trans (p i u v)

def delay (s : Bool) := if s then 49 else 3
def child (s : Bool) : Word := if s then [true] else []

theorem Window.writer (h : Window x s) : Reads reader x 0 0 [s] :=
  h.reads (m:=if s then 2 else 0) (k:=20) (by decide) (by cases s <;> rfl) tap6
    (by cases s <;> decide +kernel) (by cases s <;> decide)

theorem Window.child (h : Window x s) : Reads reader x (delay s) 3 (child s) := by
  cases s
  · exact h.reads (m:=3) (k:=20) (by decide) rfl tap6 (by decide +kernel) (by decide)
  exact h.reads (m:=51) (k:=13) (by decide) rfl tap9 (by decide +kernel) (by decide +kernel)

end Rule30.HiddenTile.Spruce
