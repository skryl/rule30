import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderLatchGate

/-! The western command compiler can hand the register to any
continuation beginning in the cleared state. The extra preparation
depends only on the second bit. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Latch
open Carrier (Agree ray)

def program (y : Row) : List Cell → Row
  | [] => y
  | c::cs => lay c.program (shift (program y cs) (-2))

def enters (x y : Row) (q : Bool) := Agree 0 x y ∧ loaded q (scan x)

theorem beginsWith {y : Row} (z : head y=(false,false)) (cs : List Cell) :
    head (program y cs)=(false,false) := by
  cases cs with
  | nil => exact z
  | cons c cs =>
    obtain ⟨us,g⟩ := starts c
    rw [program,g,lay,List.foldr_cons]
    exact front (fun _ _ => rfl)

theorem continueAt {x y : Row} {q : Bool} {cs : List Cell} (z : head y=(false,false))
    (h : enters x (program y cs) q) : enters (checkpoint x cs) y (eval q cs) := by
  induction cs generalizing x q with
  | nil =>
    rw [show checkpoint x []=x by funext i;simp [checkpoint,ticks,shift,ray,Rule30.run]]
    exact h
  | cons c cs ih =>
    obtain ⟨a,b⟩ := h
    rw [program] at a
    obtain ⟨u,v⟩ := read a
    rw [duration] at u v
    have f := beginsWith z cs
    rw [head,Prod.mk.injEq] at f
    have k := v.trans (finish c b)
    rw [scan,carry,Prod.mk.injEq,Prod.mk.injEq,Prod.mk.injEq] at k
    rw [compose,eval,List.foldl_cons]
    apply ih (q:=c.next q)
    refine ⟨?_,k.2.2⟩
    intro j l
    by_cases g : j=0
    · subst j;exact k.2.1.trans f.2.symm
    by_cases e : j= -1
    · subst j;exact k.1.trans f.1.symm
    rw [advance,shift,u _ (by omega),shift,show (-2:Int)+(2+j)=j by omega]

def row (cs : List Cell) (q s : Bool) : Row := fun i =>
  if i≤0 then program (lead s) (complete cs) i else initial cs q i

theorem east (cs : List Cell) (q s : Bool) (i : Int) (l : 2<i) : row cs q s i=false := by
  rw [row,if_neg (by omega)]
  exact Order.east _ _ _ l

theorem single (cs : List Cell) (s : Bool) (i : Int) (l : i≠1) :
    row cs false s i=row cs true s i := by
  unfold row
  rw [initial,initial,Order.single _ _ l]

theorem start (cs : List Cell) (q s : Bool) :
    enters (row cs q s) (program (lead s) (complete cs)) q := by
  refine ⟨?_,rfl,rfl⟩
  intro j b
  rw [row,if_pos b]

theorem handoff (cs : List Cell) (q s : Bool) :
    enters (checkpoint (row cs q s) (complete cs)) (lead s) (eval q cs) := by
  have a := continueAt (first s) (start cs q s)
  rwa [completed] at a

def launch (cs : List Cell) := ticks (complete cs)+61
def place (cs : List Cell) : Int := 2*↑(complete cs).length+16

theorem arrives (cs : List Cell) (q s : Bool) :
    ready (shift (ray (row cs q s) (launch cs)) (place cs)) (eval q cs) s := by
  have a := handoff cs q s
  have r : ∀x : Row,∀n : Nat,∀j : Int,
      Wake.view (ray (shift (ray x n) j) 21) 8=shift (ray x (n+61)) (j+16) := by
    intro x n j
    funext i
    rw [Wake.view,translate,translate,← Carrier.add,← Carrier.add,shift,shift,shift,
      show j+(2*↑(8:Nat)+i)=j+16+i by omega]
  have b := load a.1 a.2
  rw [checkpoint,r] at b
  exact b

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Latch
