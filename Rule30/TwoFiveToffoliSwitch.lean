import Rule30.TwoFiveToffoliReuse

/-! A 14-tick conditional write. Four independent one-cell
literals and an incoming bit select the result. All 14 pairs
at the left edge are independent of all five inputs. This makes
one common inverse suffice for any following operations. -/
namespace Rule30.Two.Feedback.Five.Toffoli.Switch
open Routing Routing.Op Packet Plan.Packed
open Ruler (frame)
open Guarded (after)
open Rotor.Front (shift)

structure Cmd where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  deriving DecidableEq, Repr

def Cmd.code (s : Cmd) :=
  6605673+65536*s.a.toNat+33554432*(s.b.toNat+2*s.c.toNat+4*s.d.toNat)
def Cmd.act (s : Cmd) (q : Bool) :=
  s.a ^^ ((q || s.d) && !(s.b || s.c))

def normal : Cmd := ⟨false,false,false,false⟩
def op : Op := ⟨14,28,normal.code,14⟩
def make (s : Cmd) (y : Row) : Row := fun j =>
  if -28≤j then s.code.testBit (j+28).toNat else op.load y j

def Armed (x : Row) (s : Cmd) := Has x (-28) 28 s.code

private theorem safe : op.Safe := by constructor <;> decide +kernel

variable {s r : Cmd} {x y z : Row}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem matchLow (s : Cmd) (t : Fin 14) :
    agree 2 (evolve s.code t.val) (evolve normal.code t.val)=true := by
  rcases s with ⟨a,b,c,d⟩
  decide +revert +kernel

private theorem table (s : Cmd) (q h : Bool) :
    agree 2 (evolve (join 1 28 s.code (q.toNat+2*h.toNat)) 14) (2+(s.act q).toNat)=true := by
  rcases s with ⟨a,b,c,d⟩
  decide +revert +kernel

theorem Armed.literals (h : Armed x s) :
    x (-12)=s.a ∧ x (-3)=s.b ∧ x (-2)=s.c ∧ x (-1)=s.d := by
  have tab (s : Cmd) :
      s.code.testBit 16=s.a ∧ s.code.testBit 25=s.b ∧
      s.code.testBit 26=s.c ∧ s.code.testBit 27=s.d := by
    rcases s with ⟨a,b,c,d⟩
    decide +revert +kernel
  obtain ⟨a,b,c,d⟩ := tab s
  exact ⟨(h 16 (by decide)).symm.trans a,(h 25 (by decide)).symm.trans b,
    (h 26 (by decide)).symm.trans c,(h 27 (by decide)).symm.trans d⟩

theorem Armed.fire (h : Armed x s) :
    after x 14 28 0=s.act (x 0) ∧ after x 14 28 1=true := by
  have b : Has x 0 2 ((x 0).toNat+2*(x 1).toNat) := by
    have tab (p q : Bool) :
        (p.toNat+2*q.toNat).testBit 0=p ∧ (p.toNat+2*q.toNat).testBit 1=q :=
      by decide +revert +kernel
    intro i hi
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact (tab (x 0) (x 1)).1
    exact (tab (x 0) (x 1)).2
  have f := (Has.append h b).after (m:=2) 14 (by decide)
  have g := f.replace (Nat.le_refl _) (table s (x 0) (x 1))
  have bits (v : Bool) : (2+v.toNat).testBit 0=v ∧ (2+v.toNat).testBit 1=true :=
    by decide +revert +kernel
  exact ⟨(g 0 (by decide)).symm.trans (bits _).1,(g 1 (by decide)).symm.trans (bits _).2⟩

private theorem Armed.edge (h : Armed x s) {t : Nat} (ht : t<14) :
    Has (frame x t) (-28) 2 (evolve normal.code t) := by
  have e := (Has.after h t (m:=2) (by omega)).replace (Nat.le_refl _) (matchLow s ⟨t,ht⟩)
  intro i hi
  rw [frame,show (-28:Int)+i+t= -28+t+i by omega]
  exact e i hi

theorem Armed.protect (h : Armed x s) (k : Armed z r)
    (e : ∀ i< -28, x i=z i) :
    ∀ t≤14, ∀ j< -28, frame x t j=frame z t j := by
  intro t
  induction t with
  | zero => simp only [Ruler.origin];exact fun _ => e
  | succ t ih =>
    intro ht j hj
    have eq (i : Int) (hi : i≤ -27) : frame x t i=frame z t i := by
      by_cases lo : i< -28
      · exact ih (by omega) i lo
      have u := (h.edge (t:=t) (by omega) (i+28).toNat (by omega)).symm.trans
        (k.edge (by omega) _ (by omega))
      rwa [show (-28:Int)+↑(i+28).toNat=i by omega] at u
    rw [Ruler.add,Ruler.add,Rotor.tick,Rotor.tick,eq _ (by omega),eq _ (by omega),eq _ (by omega)]

theorem loaded (h : LeftEq x (make s y)) : Armed x s ∧ LeftEq (after x 14 28) y := by
  have a : Armed x s := by
    intro i hi
    rw [h _ (by omega),make,if_pos (by omega),show ((-28:Int)+i+28).toNat=i by omega]
  obtain ⟨m,n⟩ := ready safe y
  have k : Armed (op.load y) normal := m
  have low (i : Int) (hi : i< -28) : x i=op.load y i := by
    rw [h _ (by omega),make,if_neg (by omega)]
  refine ⟨a,fun j hj => ?_⟩
  rw [after,shift,a.protect k low 14 (by decide) _ (by omega),frame,
    show j+ -↑(28:Nat)+↑(14:Nat)=j+↑(14:Nat)-↑(28:Nat) by omega]
  exact n j hj

theorem edit (s r : Cmd) (y : Row) (j : Int) :
    make s y j≠make r y j ↔ (j= -12 ∧ s.a≠r.a) ∨
    (j= -3 ∧ s.b≠r.b) ∨ (j= -2 ∧ s.c≠r.c) ∨ (j= -1 ∧ s.d≠r.d) := by
  rw [make,make]
  by_cases low : j< -28
  · simp [show ¬(-28:Int)≤j by omega,show j≠ -12 by omega,show j≠ -3 by omega,
      show j≠ -2 by omega,show j≠ -1 by omega]
  rw [if_pos (by omega),if_pos (by omega)]
  by_cases high : 0≤j
  · have top (s : Cmd) : s.code.testBit (j+28).toNat=false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
        (show s.code < 2^28 by rcases s with ⟨a,b,c,d⟩;decide +revert +kernel)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [top,show j≠ -12 by omega,show j≠ -3 by omega,
      show j≠ -2 by omega,show j≠ -1 by omega]
  have tab (s : Cmd) (i : Fin 28) :
      s.code.testBit i.val=(if i.val=16 then s.a else if i.val=25 then s.b else
      if i.val=26 then s.c else if i.val=27 then s.d else normal.code.testBit i.val) := by
    rcases s with ⟨a,b,c,d⟩
    decide +revert +kernel
  rw [tab s ⟨(j+28).toNat,by omega⟩,tab r ⟨(j+28).toNat,by omega⟩]
  dsimp only
  by_cases h1 : j= -12
  · subst j;simp
  by_cases h2 : j= -3
  · subst j;simp
  by_cases h3 : j= -2
  · subst j;simp
  by_cases h4 : j= -1
  · subst j;simp
  simp [h1,h2,h3,h4,show (j+28).toNat≠16 by omega,show (j+28).toNat≠25 by omega,
    show (j+28).toNat≠26 by omega,show (j+28).toNat≠27 by omega]

def tile (s : Cmd) : Guarded.Tile where
  ticks := 14
  cells := 28
  pos := by decide
  act := s.act
  make := make s
  Observed x := Armed x s
  preserve := by
    intro y z w h i lo hi
    rw [make,make]
    split
    · rfl
    exact Routing.Op.preserve safe h i lo hi
  send := by
    intro x y h _
    obtain ⟨a,b⟩ := loaded h
    exact ⟨a,b,a.fire⟩

end Rule30.Two.Feedback.Five.Toffoli.Switch
