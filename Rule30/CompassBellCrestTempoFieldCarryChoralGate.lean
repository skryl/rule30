import Rule30.CompassBellCrestTempoFieldCarryChoralStage

/-! The complete high strip traverses all seventy-one Field
components. The low end is the actual two-contact Queue result. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Choral
open Pulse (Word)
open Recur


open Rule30.HiddenTile (Strip)
open Rule30.HiddenTile.Pine (Below put)
open Rule30.HiddenTile.Fir (view)
open Routing.Op (LeftEq)

variable {x y : Row} {j : Int} {a b : Bool} {n r v : Nat}

theorem transmit (h : BaseAt x j y n)
    (s : Strip x (j+↑n) (7*n+r) v) :
    Strip (run x (8*n)) j r (Duo.series n v) := by
  induction n generalizing x v with
  | zero =>
    rw [Int.natCast_zero,Int.add_zero,Nat.mul_zero,Nat.zero_add] at s
    exact s
  | succ n ih =>
    have g : Strip x (j+↑(n+1:Nat)-9) (9+(7*(n+1)+r)) (Duo.body v) :=
      Rule30.HiddenTile.Pace.join (l:=9) h.fitted.last s (by decide)
    have p := Duo.rolled g 8
    rw [show j+↑(n+1:Nat)-9+↑(8:Nat)=j+↑n by omega,
      show 9+(7*(n+1)+r)-2*8=7*n+r by omega] at p
    rw [show 8*(n+1)=8+8*n by omega,run_add,Duo.series]
    exact ih h.next p

theorem launch (h : LeftEq x (Recur.load b y)) (s : Has x 0 (slow a)) :
    Strip (run x 1100) (-1100) (raised a b).size (raised a b).bits := by
  have g := Recur.start h
  have p := g.2
  rw [prepare,←primerEq] at p
  have u := (drive _ _ p s).2.1
  rw [show (1100:Nat)=20*55 by rfl,series] at u
  exact u

theorem gate (h : LeftEq x (Recur.load b y)) (s : Has x 0 (slow a)) :
    Strip (run x 1668) (-1182) ((raised a b).size-486) (fieldLine a b) := by
  have g := Recur.start h
  have p := g.arrive.1
  have m : Strip (run x 1100) (-1100-↑(11:Nat)) 11 (mask 9 b) := by
    intro i l
    have q := p (-1100-↑(11:Nat)+↑i) (by omega)
    rw [plug,if_neg (by omega),
      show ((-1100:Int)-↑(11:Nat)+↑i-(0-1111)).toNat=i by omega] at q
    exact q
  have z := Rule30.HiddenTile.Pace.join (l:=11) m (launch h s) (short _ _)
  have e := (enough a b).1
  rw [show 11+(raised a b).size=7*71+((raised a b).size-486) by omega] at z
  rw [show (1668:Nat)=1100+8*71 by rfl,run_add]
  exact transmit g.stage.1 z

theorem guard (h : LeftEq x (Recur.load b y)) (s : Has x 0 (slow (x 0))) :
    Strip (exitAt x) 0 ((raised (x 0) b).size-487) (upper (x 0) b) := by
  have g := (Recur.start h).advance (Recur.lock _)
  have p : Strip (run x 1668) (-1182-↑(1:Nat)) 1 1 := by
    intro i l
    rw [show i=0 by omega,Int.natCast_zero,Int.add_zero,g.2 _ (by omega),
      Recur.mount,put,if_neg (by omega)]
    decide
  have m := Rule30.HiddenTile.Pace.join (l:=1) p (gate h s) (by decide)
  have u := Duo.rolled m 2
  have z := (enough (x 0) b).1
  rw [←run_add,show 1+((raised (x 0) b).size-486)-2*2=(raised (x 0) b).size-489 by omega] at u
  have e := transmitted h
  have k : Strip (exitAt x) (2-↑(2:Nat)) 2 (if x 0=b then 2 else 3) := by
    intro i l
    rcases show i=0 ∨ i=1 by omega with rfl|rfl
    · rw [show (2:Int)-↑(2:Nat)+↑(0:Nat)=0 by omega,e.2.1]
      cases x 0 <;> cases b <;> decide
    rw [show (2:Int)-↑(2:Nat)+↑(1:Nat)=1 by omega,e.2.2]
    split <;> decide
  have l : Strip (exitAt x) 2 ((raised (x 0) b).size-489)
      (Rule30.HiddenTile.Pace.roll (2*fieldLine (x 0) b+1) 2) := by
    intro i f
    rw [exitAt,view,show -1183+(2+↑i)= -1182-↑(1:Nat)+↑(2:Nat)+↑i by omega]
    exact u i f
  have a := Rule30.HiddenTile.Pace.join (l:=2) k l (by split <;> decide)
  rw [show 2+((raised (x 0) b).size-489)=(raised (x 0) b).size-487 by omega] at a
  exact a

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Choral
