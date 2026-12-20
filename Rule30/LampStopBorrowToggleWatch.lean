import Rule30.LampStopBorrowTogglePair
import Rule30.HiddenTileRelayPulse

/-!
A site to the east of the moving interface is determined by the
current word. To its west, read backwards from the following word
and this word's effective border. These cones meet over all seven
sites of the stationary carry detector for all 24 ticks.
-/
namespace Rule30.LampStop.Borrow.Toggle.Watch
open HiddenTile
open Restart (ladder rewind)
open Pair (edge raw)
open Ruler (frame)

def detector : Detector := ⟨-19,[false,true,true,false,true,false,true],by decide⟩
def sensor (a b : Word) (t j : Nat) :=
  if t≤4+j then (Relay.play a.bits t).testBit (4+j-t)
  else rewind a.clock t (24-t) (raw b) (t-(5+j))

def shows (a b : Word) (t : Nat) :=
  (List.range 7).all fun j => sensor a b t j == (86:Nat).testBit j

private def points (x : Row) (t i : Nat) :=
  (frame x t (-23-↑i),frame x t (-23-↑i+1))
private def below (x : Row) (t i : Nat) := frame x t (-23-↑i-1)

variable {a b : Word} {x : Row} {t j : Nat}

private theorem shift (x : Row) (t i : Nat) :
    points x t (i+1)=Station.prepend (points x t i) (below x (t+1) i) := by
  rw [points,points,below,Station.prepend,HiddenTile.advance,
    show -23-↑(i+1:Nat)= -23-↑i-1 by omega,show -23-↑i-1+1= -23-↑i by omega,
    show -23-↑i-1+2= -23-↑i+1 by omega]
  simp [localRule]

private theorem pull (v : a.Valid) (h : Strip x (-23) 24 a.bits) (l : t<24)
    (i : Nat) :
    below x t i=(ladder (a.clock t) (below x (t+1)) (i+1)).1 := by
  have aux (m : Nat) :
      edge (points x t m)=edge (ladder (a.clock t) (below x (t+1)) m) := by
    induction m with
    | zero =>
      obtain ⟨q,e,z⟩ := v x h t l
      have f := e 0 (by decide)
      have g := e 1 (by decide)
      simp only [Int.natCast_zero,Int.add_zero,Int.natCast_one] at f g
      rw [points,Int.natCast_zero,Int.sub_zero,f,g,←z,ladder]
      exact (by decide : ∀p : Fin 4,
        edge (p.val.testBit 0,p.val.testBit 1)=
        edge ((canonical p.val).testBit 0,(canonical p.val).testBit 1)) q
    | succ m ih =>
      rw [shift,ladder]
      have u (z y : Bool × Bool) (h : edge z=edge y) (r : Bool) :
          Station.prepend z r=Station.prepend y r := by
        simp only [edge,Prod.mk.injEq] at h
        unfold Station.prepend
        rw [h.2,h.1]
      rw [u _ _ ih]
  have z := congrArg Prod.fst (aux (i+1))
  simp only [edge,points,show -23-↑(i+1:Nat)= -23-↑i-1 by omega] at z
  exact z

private theorem backward (v : a.Valid) (h : Strip x (-23) 24 a.bits)
    (k : Strip (run x 24) (-23) 24 b.bits) (r m : Nat) (l : r+m=24) :
    ∀i, i<24 → below x r i=rewind a.clock r m (raw b) i := by
  induction m generalizing r with
  | zero =>
    intro i hi
    rw [below,frame,show r=24 by omega,show -23-↑i-1+↑(24:Nat)=1-↑i-1 by omega,rewind]
    exact Pair.matchesRaw k _ hi
  | succ m ih =>
    intro i hi
    rw [pull v h (by omega),rewind]
    exact congrArg Prod.fst (Birch.sameLadder _ _ (fun j u => ih (r+1) (by omega) j (by omega)))

theorem read (v : a.Valid) (h : Strip x (-23) 24 a.bits)
    (k : Strip (run x 24) (-23) 24 b.bits) (l : t<24) (u : j<7) :
    run x t (-19+↑j)=sensor a b t j := by
  rw [sensor]
  split
  · have g := Relay.evolve h t (4+j-t) (by omega)
    rwa [frame,show -23+↑(4+j-t)+↑t= -19+↑j by omega] at g
  have g := backward v h k t (24-t) (by omega) (t-(5+j)) (by omega)
  rwa [below,frame,show -23-↑(t-(5+j))-1+↑t= -19+↑j by omega] at g

theorem measured (v : a.Valid) (h : Strip x (-23) 24 a.bits)
    (k : Strip (run x 24) (-23) 24 b.bits) (l : t<24) :
    detector.fires (run x t) ↔ shows a b t=true := by
  have z : ∀i : Fin detector.pattern.length,
      detector.pattern.get i=(86:Nat).testBit i.val := by decide +kernel
  rw [Detector.fires,shows,List.all_eq_true]
  constructor
  · intro e i f
    have j := List.mem_range.mp f
    apply beq_iff_eq.mpr
    rw [←read v h k l j,←z ⟨i,j⟩]
    exact e ⟨i,j⟩
  intro e i
  rw [z,show detector.start= -19 from rfl,read v h k l i.isLt]
  exact beq_iff_eq.mp (e i.val (List.mem_range.mpr i.isLt))

end Rule30.LampStop.Borrow.Toggle.Watch
