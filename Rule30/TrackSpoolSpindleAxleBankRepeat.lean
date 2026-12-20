import Rule30.TrackSpoolSpindleAxleBankStep

/-!
The bank need not be written again after a visit. A common return
of the finite east recovers the register and each unread record.
Changing only an actual control cell on any visit affects that
transition and its suffix as predicted. Each trial is separate.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Bank
open Ruler (frame)
set_option maxHeartbeats 1050000
set_option maxRecDepth 5200

def clock (T L n : Nat) := Pulse.delay L (-(target T n)).toNat
def readTime (T L n i m : Nat) := beginAt T n+time i+clock T L n*m
def lower (j : Int) (w : List Entry) := stop (line j w.length)
def Visit (x : Row) (j : Int) (b : Bool) (e : Entry) (w : List Entry) :=
  let y := frame x 2
  let n := (e::w).length
  raw x j=b ∧ x (read j)=e.2 ∧ y (j+4)=(!b) ∧
    raw (frame x 1956) (move j)=act e b ∧
    out (frame x (time n+endTime)) (lower j (e::w))=eval (e::w) b ∧
    ∀d : Bool,
      let z := edit y j d
      z (j+4)=(!d) ∧ (∀i,i≠j+4 → z i=y i) ∧
      raw (frame z 1954) (move j)=act e d ∧
      out (frame z (time n+endTime-2)) (lower j (e::w))=eval (e::w) d

variable {x y : Row} {j : Int} {T L : Nat} {b : Bool}
  {e : Entry} {w p r : List Entry}

theorem recurs (h : Pulse.Blank x ↑L) (n t m : Nat) :
    ∀i,target T n≤i → frame x (t+clock T L n*m) i=frame x t i := by
  intro i l
  induction m with
  | zero => rw [Nat.mul_zero,Nat.add_zero]
  | succ m ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact (Rule30.Pulse.periodic h _ _ i (by omega)).trans ih

theorem transfer (s : State x j b (e::w))
    (a : ∀i,lower j (e::w)≤i → y i=x i) : Visit y j b e w := by
  have p : lower j (e::w)=j-2954-↑(width w.length)-346 := by
    unfold lower stop line width
    rw [List.length_cons]
    omega
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [raw,a _ (by omega)]
    exact s.signal
  · rw [read,a _ (by omega)]
    exact s.datum
  · rw [Ruler.same a _ _ (by omega)]
    exact s.probe
  · rw [raw,move,Ruler.same a _ _ (by omega)]
    exact s.step.signal
  · rw [out,Ruler.same a _ _ (by omega)]
    exact s.output
  intro d
  have c (i : Int) (l : lower j (e::w)≤i) :
      edit (frame y 2) j d i=edit (frame x 2) j d i := by
    rw [edit,edit,HiddenTile.Cascade.set,HiddenTile.Cascade.set,Ruler.same a _ _ l]
  refine ⟨if_pos rfl,fun i l=>if_neg l,?_,?_⟩
  · rw [raw,move,Ruler.same c _ _ (by omega)]
    exact (s.reread d).signal
  rw [out,Ruler.same c _ _ (by omega)]
  exact s.changed d

theorem Boot.loop (h : Boot x T L b) (p : List Entry) (e : Entry) (w : List Entry)
    (m : Nat) :
    let u := p++e::w
    let y := plant x T u
    let j := line (register T u.length) p.length
    y (read j)=e.2 ∧ Visit (frame y (readTime T L u.length p.length m)) j (eval p b) e w := by
  let u := p++e::w
  let y := plant x T u
  let k := beginAt T u.length
  have a := h.loaded u
  have z := h.blank u k (Nat.le_of_lt (ordered T _).1)
  have g := State.prefixRun (p:=p) (r:=e::w) a
  have v := recurs (T:=T) z u.length (time p.length) m
  have j : lower (line (register T u.length) p.length) (e::w)=target T u.length := by
    unfold target lower stop line width u
    rw [List.length_append]
    omega
  refine ⟨literalData (p:=p) (e:=e) (w:=w) (literal x T u),transfer g ?_⟩
  intro i l
  rw [j] at l
  change frame y (k+time p.length+clock T L u.length*m) i=frame (frame y k) (time p.length) i
  rw [Nat.add_assoc,Ruler.add]
  exact v _ l

end Rule30.TrackSpool.Spindle.Axle.Bank
