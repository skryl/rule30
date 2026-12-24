import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridge

/-! A receiving program writes an independent latch and emits
the result through the same port. Positions use the westbound
ray frame except at the eastbound receiving boundary. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge
open Carrier (Agree ray)
open Commands (Op)

structure Port where
  time : Nat
  pos : Nat
  phase : (pos+8*time)%14=0

def Port.atRow (p : Port) (x : Row) := shift (ray x p.time) p.pos

def Port.sends (p : Port) (x : Row) (q : Bool) := valid (p.atRow x) [] q

def start (cs : List Cell) : Port :=
  ⟨Latch.launch cs,2*(complete cs).length+16,by
    have g := aligned cs
    unfold Latch.launch
    omega⟩

theorem startPos (cs : List Cell) : ((start cs).pos : Int)=Latch.place cs := by
  simp [start,Latch.place]

theorem initialPort (cs : List Cell) (q s : Bool) :
    Latch.ready ((start cs).atRow (Latch.row cs q s)) (eval q cs) s := by
  rw [Port.atRow,startPos]
  exact Latch.arrives cs q s

private theorem past {x : Row} {k : Nat} (n : Nat)
    (h : Far (ray x n) k (8*↑n)) : Far x (k+15*n) 0 := by
  induction n generalizing k with
  | zero =>
    rw [show ray x 0=x by funext i;simp [ray,Rule30.run],Int.natCast_zero,Int.mul_zero] at h
    exact h
  | succ n ih =>
    rw [Carrier.add,show (8:Int)*↑(n+1:Nat)=8*↑n+8 by omega] at h
    rw [show k+15*(n+1)=k+15+15*n by omega]
    exact ih (earlier h)

theorem Port.west {p : Port} {x : Row} {q : Bool} (h : p.sends x q) :
    Agree (-14-15*↑p.time) x wall := by
  have a : Agree 0 (shift (ray x p.time) p.pos) terminal := h.1
  have f : Far (ray x p.time) 14 (8*↑p.time) := by
    intro j b
    have z := a (-↑j-↑p.pos) (by omega)
    rw [shift,show ↑p.pos+(-↑j-↑p.pos)= -↑j by omega,terminal,if_neg (by omega)] at z
    have g := p.phase
    exact z.trans (periodic _ _ (by omega))
  intro i l
  have z := past p.time f (-i).toNat (by omega)
  rwa [Int.zero_sub,show -↑(-i).toNat=i by omega] at z

structure Channel where
  time : Nat
  distance : Int
  before : Nat → Op
  aligned : time%7=0

def Channel.receives (c : Channel) (x : Row) (q : Bool) :=
  (∀t : Nat,t<c.time → line x c.distance t=c.before t) ∧
  line x c.distance c.time=(q,true)

def Channel.attach (c : Channel) (cs : List Cell) (s : Bool) (x : Row) :=
  join c.before (Latch.program (Latch.lead s) (complete cs)) c.time x c.distance

def Channel.next (c : Channel) (cs : List Cell) : Port :=
  ⟨c.time+(start cs).time,2*c.time+(start cs).pos,by
    have a := c.aligned
    have g := (start cs).phase
    omega⟩

theorem Channel.reception {c : Channel} {x : Row} {q : Bool} (h : c.receives x q)
    (cs : List Cell) (s : Bool) :
    Latch.enters (east (c.attach cs s x) c.time)
      (Latch.program (Latch.lead s) (complete cs)) q :=
  transfer h.1 h.2 _

private theorem runLatch {x : Row} {q s : Bool} {cs : List Cell}
    (h : Latch.enters x (Latch.program (Latch.lead s) (complete cs)) q) :
    Latch.ready ((start cs).atRow x) (eval q cs) s := by
  have a := Latch.continueAt (Latch.first s) h
  rw [completed] at a
  have b := Latch.load a.1 a.2
  have g : ∀z : Row,∀n : Nat,∀i : Int,
      Wake.view (ray (shift (ray z n) i) 21) 8=shift (ray z (n+61)) (i+16) := by
    intro z n i
    funext j
    rw [Wake.view,translate,translate,← Carrier.add,← Carrier.add,shift,shift,shift,
      show i+(2*↑(8:Nat)+j)=i+16+j by omega]
  rw [checkpoint,g] at b
  rw [Port.atRow,startPos]
  exact b

theorem Channel.reload {c : Channel} {x : Row} {q : Bool} (h : c.receives x q)
    (cs : List Cell) (s : Bool) :
    Latch.ready ((c.next cs).atRow (c.attach cs s x)) (eval q cs) s := by
  have g (y : Row) : (c.next cs).atRow y=(start cs).atRow (east y c.time) := by
    funext j
    rw [Port.atRow,Port.atRow,east,translate,←Carrier.add,shift,shift,shift]
    simp [next,Int.add_assoc]
  rw [g]
  exact runLatch (reception h cs s)

theorem Channel.emit {c : Channel} {x : Row} {q : Bool} (h : c.receives x q)
    (cs : List Cell) (s : Bool) :
    (c.next cs).sends (c.attach cs s x) (eval q cs) :=
  (reload h cs s).1

theorem Channel.shared (c : Channel) (cs : List Cell) (s : Bool) (x y : Row) :
    Agree 0 (c.attach cs s x) (c.attach cs s y) := by
  intro j l
  rw [attach,attach,join,join,if_pos l,if_pos l]

theorem Channel.copy (c : Channel) (cs : List Cell) (s : Bool) (x : Row)
    (i : Int) (l : 0<i) : c.attach cs s x i=x (i-c.distance) := by
  rw [attach,join,if_neg (by omega)]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge
