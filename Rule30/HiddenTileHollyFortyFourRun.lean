import Rule30.HiddenTileHollyFortyFourCode
import Rule30.HiddenTileBirchTail
import Rule30.PacketSpatial

/-! The same five cells in the moving frame recover any chosen
five-bit word after every lap on a single unmodified orbit. -/
namespace Rule30.HiddenTile.Holly.Home.FortyFour
open Fir (view)
open Routing.Op (LeftEq)
open Rule30.Packet (evolve)

def tap (j : Fin 5) : Nat := [23,25,30,33,35][j.val]!
def live (i : State) : Value := [29, 4, 15, 16, 19, 18, 17, 25, 21, 31, 22, 24, 28, 14, 13, 8, 6, 29, 26, 7, 3, 0, 20, 5, 10, 17, 2, 10, 15, 23, 1, 27, 30, 0, 4, 22, 3, 11, 9, 3, 6, 24, 12, 10][i.val]!
def encode (v : Value) : State := [21, 30, 26, 20, 1, 23, 16, 19, 15, 38, 24, 37, 42, 14, 13, 2, 3, 6, 5, 4, 22, 8, 10, 29, 11, 7, 18, 31, 12, 0, 32, 9][v.val]!

theorem allValues (v : Value) : live (encode v)=v := by decide +revert +kernel

def build : Nat → Row → Row
  | 0,y => y
  | k+1,y => feed (build k y)

def phase (i : State) : Nat → State
  | 0 => i
  | k+1 => next (phase i k)

def orbit (x : Row) (k : Nat) := view (run x (18*k)) (-6*↑k)

def circulating : Row := fun j =>
  if j<0 then build ((-j).toNat/24+1) (fun _ => false) j else false

def place (y : Row) (i : State) : Row := fun j =>
  if j<0 then y j else (code i).testBit j.toNat

theorem placed (y : Row) (i : State) : Ready (place y i) y i := by
  constructor
  · intro j l;exact if_pos l
  intro j _
  simp [place,show ¬(↑j:Int)<0 by omega]

variable {x y : Row} {i : State} {k : Nat}

theorem same (j : Int) (l : j<0)
    (g : ∀t,j+24≤t → t<0 → x t=y t) : feed x j=feed y j := by
  apply Rule30.TagRelay.Direct.agrees (n:=(-j-24).toNat) _ _ _ _ _ j (by omega) l
  intro k a b
  exact g _ (by omega) b

theorem stable (n m : Nat) (j : Int) (l : j<0)
    (a : -j≤24*↑n) (b : -j≤24*↑m) :
    build n x j=build m y j := by
  induction n generalizing m j with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [build,build]
      apply same _ l
      intro t p q
      exact ih _ _ q (by omega) (by omega)

theorem installed : LeftEq circulating (feed circulating) := by
  intro j l
  rw [circulating,if_pos l,build]
  apply same _ l
  intro u a b
  rw [circulating,if_pos b]
  exact stable _ _ _ b (by omega) (by omega)

theorem origin (x : Row) : orbit x 0=x := by
  funext j;simp [orbit,view,run]

theorem forward (x : Row) (k : Nat) : orbit x (k+1)=slide (orbit x k) := by
  funext j
  rw [slide,orbit,orbit,Fir.view_run,←run_add,Nat.mul_succ,view,view,view]
  congr 1;omega

theorem phase.add (i : State) (k m : Nat) : phase i (k+m)=phase (phase i k) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.add_succ,phase,ih,phase]

theorem phase.cycle (i : State) (k : Nat) : phase i (k+44)=phase i k := by
  have h : ∀j : State,phase j 44=j := by decide +kernel
  rw [phase.add,h]

theorem Ready.after (g : Ready x (build k y) i) :
    Ready (orbit x k) y (phase i k) := by
  induction k generalizing y with
  | zero => rw [origin];exact g
  | succ k ih =>
    have e : build (k+1) y=build k (feed y) := by
      clear g ih
      induction k with
      | zero => rfl
      | succ k a => rw [build,a];rfl
    rw [e] at g
    rw [forward,phase]
    exact advance (ih g)

theorem Ready.always (g : Ready x circulating i) (n : Nat) :
    Ready (orbit x n) (feed circulating) (phase i n) := by
  induction n with
  | zero => rw [origin];exact ⟨g.base.trans installed,g.word⟩
  | succ n ih =>
    rw [forward,phase]
    exact ⟨(advance ih).base.trans installed,(advance ih).word⟩


private theorem bits (i : State) (j : Fin 5) :
    (evolve (code i) 3).testBit (tap j-3)=(live i).val.testBit j.val := by
  decide +revert +kernel

theorem Ready.taps (g : Ready x y i) (j : Fin 5) :
    run x 3 (tap j)=(live i).val.testBit j.val := by
  have l : 3≤tap j ∧ tap j≤35 := by decide +revert +kernel
  have h := g.word.after (m:=38) 3 (by have := range i;omega)
  rw [←bits,h _ (by omega)]
  congr 1;omega

theorem Ready.read (g : Ready x circulating i) (n : Nat) (j : Fin 5) :
    run x (18*n+3) (-6*↑n+↑(tap j))=(live (phase i n)).val.testBit j.val := by
  have h := (g.always n).taps j
  rw [orbit,Fir.view_run,←run_add,view] at h
  exact h

theorem phase.lap (i : State) (n : Nat) : phase i (44*n)=i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,phase.cycle,ih]

theorem Ready.restored (g : Ready x circulating i) (n : Nat) :
    Ready (view (run x (792*n)) (-264*↑n)) circulating i := by
  have h := g.always (44*n)
  rw [phase.lap,orbit,←Nat.mul_assoc,show (-6:Int)*↑(44*n:Nat)= -264*↑n by omega] at h
  exact ⟨fun j l => (h.base _ l).trans (installed _ l).symm,h.word⟩

theorem recovered {v : Value} (g : Ready x circulating (encode v)) (n : Nat) (j : Fin 5) :
    run x (792*n+3) (-264*↑n+↑(tap j))=v.val.testBit j.val := by
  have h := (g.restored n).taps j
  rw [allValues,Fir.view_run,←run_add,view] at h
  exact h

end Rule30.HiddenTile.Holly.Home.FortyFour
