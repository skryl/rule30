import Rule30.HiddenTileWillowExit

/-! Every register input uses the same raw reader. The early
comparison band lies in the packet program. -/
namespace Rule30.HiddenTile.Willow
open Rotor.Front.Pair.Compass.Queue
open Ruler (frame)
open Fir (view)
open Birch (Reads)
open Watched.Control.Motion.Vault.Ray (walk hop_bit)

variable {x : Row} {b : Bool} {m n t j : Nat}

theorem location (x : Row) (t : Nat) (i : Int) :
    frame (tape x) t i=run x (6+t) (-184+↑t+i) := by
  rw [frame,tape,Fir.view_run,←run_add,view];congr 1;omega

private theorem early (a : Strip x (-228) 228 (plate b)) (h : j+2*t<228) :
    frame x t (-228+↑j)=(walk (plate b) t).testBit j := by
  induction t generalizing j with
  | zero => rw [Ruler.origin,walk];exact a j (by omega)
  | succ t ih =>
    rw [advance,walk,hop_bit,ih (by omega),
      show (-228:Int)+↑j+1= -228+↑(j+1:Nat) by omega,
      show (-228:Int)+↑j+2= -228+↑(j+2:Nat) by omega,ih (by omega),ih (by omega)]

theorem earlyRead (h : Strip x (-228) 228 (plate b)) (l : n≤6) (j : Nat) (u : j≤36) :
    frame (tape x) n j=(walk (plate b) (6+n)).testBit (38+j) := by
  rw [location,← early h (j:=38+j) (t:=6+n) (by omega),frame]
  congr 1;omega

theorem earlyBand (h : Strip x (-228) 228 (plate b)) (l : n≤6)
    (p : (walk (plate b) (6+n) >>> 60)%2^14=(walk header (2*m) >>> 22)%2^14)
    (f : (walk (plate b) (6+(n+1))).testBit 74=true) :
    band (frame (tape x) n) 21 m := by
  constructor
  · intro i u v
    have a := congrArg (fun r : Nat => r.testBit (i.toNat-22)) p
    simp only [Nat.testBit_mod_two_pow,decide_eq_true (show i.toNat-22<14 by omega),
      Bool.true_and,Nat.testBit_shiftRight] at a
    rw [show i=↑i.toNat by omega,earlyRead h l _ (by omega),
      show 38+i.toNat=60+(i.toNat-22) by omega,a,show 22+(i.toNat-22)=i.toNat by omega]
    rw [←Int.zero_add (↑i.toNat:Int)]
    exact (top.run (2*m) i.toNat).symm
  rw [←Ruler.add,location]
  have a := early h (j:=74) (t:=6+(n+1)) (by omega)
  rw [frame,f] at a
  rwa [show (-184:Int)+↑(n+1:Nat)+36= -228+↑(74:Nat)+↑(6+(n+1):Nat) by omega]

theorem writer (h : Strip x (-228) 228 (plate b)) : Reads reader (tape x) 0 0 [b] :=
  (earlyBand h (n:=0) (m:=if b then 2 else 0) (by decide)
    (by cases b <;> decide +kernel) (by cases b <;> decide)).reads (by cases b <;> rfl) tap6

theorem stop (h : Strip x (-228) 228 (plate false)) : Reads reader (tape x) 3 3 [] :=
  (earlyBand h (n:=6) (m:=3) (by decide) (by decide +kernel) (by decide)).reads
    (n:=3) rfl tap6

end Rule30.HiddenTile.Willow
