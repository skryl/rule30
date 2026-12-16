import Rule30.ForwardLoomAtlasPlan

/-! Eleven constant eastern sites make the first answer return after
fifteen ticks, simultaneously with the next answer. Subsequent gaps
use a general period bound. -/
namespace Rule30.ForwardLoom.Atlas
open Braid.Scan
open Packet (Has evolve)
open Plan.Packed (join)

def cap (j : Int) := (1055:Nat).testBit (j-7).toNat
def start (w : Nat → Bool) := (script w).seed (w 0) (w 1) (w 2) cap
def stamp (n : Nat) := 15*pick n+11
def ray (i : Nat) : Int := -24*↑(pick i)-12
def value (w : Nat → Bool) (i : Nat) := rule110 (w i) (w (i+1)) (w (i+2))

theorem rightBlank (w : Nat → Bool) (j : Int) (l : 17<j) : start w j=false := by
  rw [start,Braid.Scan.Plan.seed,if_neg (by omega),if_neg (by omega),cap]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1055<2^11)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem scanAt (w : Nat → Bool) (i : Nat) : (script w).mode (pick i)=.scan := by
  exact control _ (positive (pick i))

theorem serial (w : Nat → Bool) (i : Nat) :
    run (start w) (stamp i) (↑(stamp i)+ray i)=value w i := by
  have p := (script w).runScan (w 0) (w 1) (w 2) cap _ (scanAt w i)
  change _=rule110 (pair w (pick i)).1 (pair w (pick i)).2 (pin w (pick i)) at p
  rw [windows,placed] at p
  rw [show ↑(stamp i)+ray i=site (pick i)-1 by unfold stamp ray site;omega]
  exact p

theorem caps (w : Nat → Bool) : Has (start w) 7 34 1055 := by
  intro i _
  rw [start,Braid.Scan.Plan.seed,if_neg (by omega),if_neg (by omega),cap,
    show (7+(i:Int)-7).toNat=i by omega]

theorem check : ∀s a b c : Bool,
    (evolve (join 1 24 (gate .scan s).bits (join 1 7 (stored a b c) 1055)) 26).testBit 12=
      rule110 a b c := by decide +kernel

theorem firstAgain (w : Nat → Bool) : run (start w) 26 14=value w 0 := by
  let p := (script w).runAll (w 0) (w 1) (w 2) cap 0
  have h := p.1.trans (installed _ 0)
  have e (x : Row) : atTurn x 0=x := by funext i;simp [atTurn,Braid.view,site,run]
  rw [e,Braid.Scan.Plan.apply] at h
  have a := p.2
  rw [e] at a
  have g : Has (start w) (-24) 24 (gate .scan ((script w).incoming 0)).bits :=
    (prepared h).1
  have x := g.append (Packet.Has.append a (caps w))
  exact (x.after 26 (m:=13) (by decide) 12 (by decide)).symm.trans (check _ _ _ _)

end Rule30.ForwardLoom.Atlas
