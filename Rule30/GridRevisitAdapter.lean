import Rule30.HiddenTileHollyReturn
import Rule30.HiddenTileTurnPacket

/-!
One contact bit with arbitrary eastern continuation can be launched
on an eastbound flight. A common sixteen-site field and a five-tick
inverse put both values in the Holly register. The output is again
one raw cell. All further western data are restored at the landing.
-/
namespace Rule30.Grid.Revisit.Adapter
open HiddenTile HiddenTile.Holly
open Ruler (frame)
open Fir (view)
open Pace (join)
open Restart (under realized)

def input (b : Bool) : Value := if b then 5 else 7
def word (b : Bool) : Turn.Prefix := (17,2^16*b.toNat+25849)
def tone (t : Nat) := (205 >>> (2*t))%4

private theorem valid : ∀ b, ∀ t : Fin 5,
    2≤(Turn.path (word b) t).1 ∧ (Turn.path (word b) t).2%4=tone t := by
  decide +kernel

private theorem last : ∀ b,
    width (entry (input b))≤(Turn.path (word b) 5).1 ∧
    (Turn.path (word b) 5).2%2^(width (entry (input b)))=data (entry (input b)) := by
  decide +kernel

def install (j : Int) (y : Row) : Row := fun i =>
  if i<j-16 then under tone (j-11) 5 (view y (11-j)) i
  else (25849:Nat).testBit (i-(j-16)).toNat

structure Ready (x : Row) (j : Int) (b : Bool) (y : Row) : Prop where
  bit : x j=b
  west : ∀i, i<j → x i=install j y i

variable {x y : Row} {j : Int} {b : Bool} {n : Nat}

theorem Ready.first (h : Ready x j b y) : Turn.Present x (j-16) 0 (word b) := by
  have p : Strip x (j-16) 16 25849 := by
    intro i hi
    rw [h.west _ (by omega),install,if_neg (by omega),show (j-16+↑i-(j-16)).toNat=i by omega]
  have q : Strip x j 1 b.toNat := by
    intro i hi
    rw [show i=0 by omega,Int.natCast_zero,Int.add_zero,h.bit]
    cases b <;> decide
  unfold Turn.Present
  rw [Ruler.origin]
  have g := join (l:=16) p q (by decide)
  exact g

theorem Ready.packet (h : Ready x j b y) :
    Holly.Packet (view (run x 5) (j-11)) y (input b) := by
  have r := realized (x:=x) (d:=5) (t:=0) (c:=tone) (j:=j-11) (y:=view y (11-j)) (by
    intro i hi
    rw [run,h.west _ (by omega),install,if_pos (by omega)]) (by
    intro t ht
    rw [Nat.zero_add,show j-11-↑(5:Nat)-↑(0:Nat)=j-16 by omega]
    have a := valid b ⟨t,ht⟩
    exact (show Strip _ _ _ _ from Turn.pathStep h.first t).trim a.1 a.2)
  rw [Nat.zero_add] at r
  constructor
  · intro i hi
    rw [view,r _ (by omega),view,show 11-j+(j-11+i)=i by omega]
  intro i hi
  have v := (show Strip _ _ _ _ from Turn.pathStep h.first 5).trim (last b).1 (last b).2 i hi
  rw [frame,show j-16+↑i+↑(5:Nat)=j-11+(0+↑i) by omega] at v
  exact v.symm

/-- Choose the output register by its very first cell. -/
def finish (f : Bool → Bool) : Holly.Map := fun i => if f (decide (i=5)) then 0 else 2

private theorem output (f : Bool → Bool) (b : Bool) :
    0<width (entry (finish f (input b))) ∧
    (data (entry (finish f (input b)))).testBit 0=f b := by
  have e : decide (input b=5)=b := by cases b <;> decide
  unfold finish
  rw [e]
  cases f b <;> decide

def east (j : Int) (n : Nat) (f : Bool → Bool) (y : Row) :=
  install j (Home.issue n (finish f) y)

theorem flight (f : Bool → Bool) (len : 40≤n) (q : x j=b)
    (p : ∀i, i<j → x i=east j n f y i) :
    let z := view (run x (12022+10*n)) (j+↑n-5763)
    z 0=f b ∧ ∀i, i<0 → z i=y i := by
  have h : Ready x j b (Home.issue n (finish f) y) := ⟨q,p⟩
  have u : Home.Flight (view (run x 5) (j-11)) n (input b) (finish f) y := ⟨len,h.packet⟩
  have v := u.output
  rw [Fir.view_run,←run_add,← Nat.add_assoc,show 5+12017=12022 by decide] at v
  have eq : view (view (run x (12022+10*n)) (j-11)) (↑n-5752)=
      view (run x (12022+10*n)) (j+↑n-5763) := by
    funext i
    rw [view,view,view]
    congr 1
    omega
  rw [eq] at v
  have t := v.word 0 (output f b).1
  rw [(output f b).2,Int.natCast_zero,Int.add_zero] at t
  exact ⟨t.symm,v.base⟩

end Rule30.Grid.Revisit.Adapter
