import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgePort

/-! During the last step before a westbound bit reaches a receiver,
the two boundary cells have already been cleared. All earlier
boundary values are governed by the terminal or the periodic wall. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge
open Carrier (Agree ray)

private theorem scanNext (x : Row) (i : Nat) :
    scan (ray x (i+1))=step (scan (ray x i)) (head (ray x i)) := by
  rw [Carrier.add,nextCells]

private theorem command {x : Row} (h : Agree 0 x terminal) (i : Nat) :
    head (ray x i)=head (ray terminal i) := by
  rw [head,head,h.after i _ (by decide),h.after i _ (by decide)]

theorem cleared {x : Row} {q : Bool} (h : valid x [] q) :
    pair (ray x 4)=(false,false) := by
  have g : Agree 0 x terminal := h.1
  have v := h.2
  rw [pair,Prod.mk.injEq]
  change clear (scan (ray x 4))
  rw [show (4:Nat)=3+1 by rfl,scanNext x 3,scanNext x 2,
    scanNext x 1,scanNext x 0,command g 0,command g 1,command g 2,
    command g 3,show ray x 0=x by funext j;simp [ray,Rule30.run]]
  generalize scan x=u at v ⊢
  obtain ⟨a,b,c,d⟩ := u
  change a=q ∧ b=true at v
  obtain ⟨rfl,rfl⟩ := v
  cases a <;> cases c <;> cases d <;> exact ⟨rfl,rfl⟩

theorem slice (x : Row) (k : Int) (t : Nat) (i : Int) :
    shift (east x t) (-k) i=ray x t (2*↑t-k+i) := by
  rw [shift,east,shift,show 2*↑t+(-k+i)=2*↑t-k+i by omega]

theorem reduceLine (x : Row) (p : Port) (m t : Nat) :
    line x (2*↑p.time-↑p.pos+8*↑m) (p.time+t)=line (p.atRow x) (8*↑m) t := by
  rw [line,line,pair,pair,slice,slice,slice,slice,Carrier.add,Port.atRow,translate,
    shift,shift]
  congr 2 <;> omega

def tailPair (m t : Nat) : Commands.Op :=
  if t+1=5*m then (false,false) else
    let j : Int := 2*↑t-8*↑m-2*↑(t/5)
    let y := ray terminal (t%5)
    (y (j+1),y (j+2))

theorem reduceCycle (x : Row) (m t : Nat) :
    line x (8*↑m) t=
    pair (shift (ray (Wake.view x (t/5)) (t%5)) (2*↑t-8*↑m-2*↑(t/5))) := by
  rw [line,pair,slice,slice,pair,Wake.view,translate,←Carrier.add,
    show 5*(t/5)+t%5=t by omega,shift,shift,shift,shift]
  congr 2 <;> omega

theorem traveling {x : Row} {q : Bool} (h : valid x [] q) (m t : Nat) (l : t<5*m) :
    line x (8*↑m) t=tailPair m t := by
  have f := endless h (t/5)
  rw [reduceCycle,tailPair]
  split
  · rw [show 2*↑t-8*↑m-2*↑(t/5:Nat)=(0:Int) by omega,
      show t%5=4 by omega]
    simp only [pair,shift,Int.zero_add]
    exact cleared f
  have g : Agree 0 (Wake.view x (t/5)) terminal := f.1
  rw [pair,shift,shift,g.after (t%5) _ (by omega),g.after (t%5) _ (by omega)]

theorem contact {x : Row} {q : Bool} (h : valid x [] q) (m : Nat) :
    line x (8*↑m) (5*m)=(flip q m,true) := by
  have f := (endless h m).2
  rw [line,pair,slice,slice,
    show 2*↑(5*m:Nat)-8*↑m=(2:Int)*↑m by omega,Prod.mk.injEq]
  exact f

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge
