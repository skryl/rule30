import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeDeepPins

/-! A simultaneous 27-site report, with a fixed 26-site prefix and
the computed bit in its last position. No timing counter is needed
to recognize the first report. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Deep
open Carrier (Agree ray)
open High (Exact Block shape entry answer push)

def symbol (q : Bool) (i : Nat) := if i=26 then q else (0x3a32400:Nat).testBit i

def tag (x : Row) (t : Nat) (q : Bool) :=
  ∀i : Nat,i<27 → Rule30.run x t (↑t+1+↑i)=symbol q i

private def frame (q : Bool) :=
  push (push (push (shape (High.count (entry q) 5)) (false,false))
    (false,true)) (false,true)

private theorem fields (q : Bool) (i : Fin 27) :
    84+i.val<(frame q).width ∧ (frame q).word.testBit (84+i.val)=symbol q i.val :=
  by decide +revert +kernel

theorem localField {x : Row} (h : record x) (k : Nat) :
    Exact (ray (Wake.view x (8*k+17)) 3) (frame (answer x)) := by
  have a : Agree 0 (Wake.view x (8*k+17)) terminal := (endless h.1 (8*k+17)).1
  have g := digit h (8*k+17) (by omega)
  have e (p : Fin 8) : High.count p (8*k+17-4)=High.count p 5 := by
    apply Fin.ext
    change (p.val+(8*k+17-4))%8=(p.val+5)%8
    omega
  rw [e] at g
  have b : Exact (ray (Wake.view x (8*k+17)) 0) (shape (High.count (entry (answer x)) 5)) := by
    rw [show ∀z : Row,ray z 0=z by intro z;funext i;simp [ray,Rule30.run]]
    exact g
  have z1 := propagate (u:=(false,false)) a 0 rfl b
  have z2 := propagate (u:=(false,true)) a 1 rfl z1
  exact propagate (u:=(false,true)) a 2 rfl z2

theorem atMarker (x : Row) (p : Port) (d : Nat) (cs : List Cell) (s : Bool) (i : Nat) :
    let t := tick p d+88
    Rule30.run (splice p d x cs s) t (↑t+1+↑i)=
      ray (Wake.view (p.atRow x) (8*lead p d+17)) 3 (↑(84+i:Nat)+1) := by
  let t := tick p d+88
  have a := Channel.same (path p d) cs s x t (2*↑t+1+↑i-distance p d)
    (by change 2*↑t<distance p d+_;omega)
  rw [show (path p d).distance+(2*↑t+1+↑i-distance p d)=(2:Int)*↑t+1+↑i by
    change distance p d+_=_;omega] at a
  have b : Rule30.run (splice p d x cs s) t (↑t+1+↑i)=
      ray x t (2*↑t+1+↑i-distance p d) := by
    rw [←a,ray,show (2:Int)*↑t+1+↑i-↑t=↑t+1+↑i by omega]
    rfl
  dsimp only
  rw [show tick p d+88=t by rfl,b,Wake.view,Port.atRow,translate,translate,translate,
    ←Carrier.add,←Carrier.add,shift,shift]
  rw [show p.time+(5*(8*lead p d+17)+3)=t by unfold t tick;omega]
  apply congrArg (ray x t)
  unfold t tick distance
  omega

theorem tagged {p : Port} {x : Row} (h : record (p.atRow x))
    (d : Nat) (cs : List Cell) (s : Bool) :
    tag (splice p d x cs s) (tick p d+88) (answer (p.atRow x)) := by
  intro i l
  obtain ⟨a,b⟩ := fields (answer (p.atRow x)) ⟨i,l⟩
  exact (atMarker _ _ _ _ _ i).trans ((localField h _ _ a).trans b)

theorem containsMarker {x : Row} {t : Nat} {q : Bool} (h : tag x t q) : marker x t := by
  intro i l
  have f (b : Bool) (j : Fin 10) : symbol b j.val=false := by decide +revert +kernel
  exact (h _ (by omega)).trans (f q ⟨i,l⟩)

theorem firstTag {p : Port} {x : Row} (h : record (p.atRow x))
    (d : Nat) (cs : List Cell) (s : Bool) :
    let y := splice p d x cs s
    let t := tick p d+88
    (∀u : Nat,u<t → ∀b : Bool,¬tag y u b) ∧ (∀b : Bool,tag y t b ↔ b=answer (p.atRow x)) := by
  have a := signal h d cs s
  have g := tagged h d cs s
  refine ⟨fun u l _ b => a.2.1 u l (containsMarker b),?_⟩
  intro b
  constructor
  · intro v
    exact (v 26 (by decide)).symm.trans (g 26 (by decide))
  rintro rfl
  exact g

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Deep
