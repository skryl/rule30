import Rule30.PentaTollEastStrikeGridFifoCadenceGlideDecode

/-! A timing word using a single one-tick pause in an eastward walk.
The two forbidden straight words overlap in their middle edge. The
first four western commands certify the entire raw cone. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Drop
open Two.Feedback.Control
open Routing.Op (LeftEq Pins)
open Packet (Has evolve)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 1500

def block (n z : Nat) : Row := fun i => z.testBit (i+↑n).toNat

theorem pack (n z m : Nat) : Has (block n z) (-↑n) m z := by
  intro i _
  rw [block,show (-↑n+(i:Int)+↑n).toNat=i by omega]

theorem invert {x y : Row} {n z w : Nat}
    (h : LeftEq x (Needle.op.load y)) (v : Pins y n (block n w))
    (cmd : ∀j : Fin 19,(140453:Nat).testBit j.val=z.testBit (n+j.val))
    (data : ∀j : Fin n,(evolve z 13).testBit j.val=w.testBit j.val) :
    Pins x (19+n) (block (19+n) z) := by
  obtain ⟨a,b⟩ := Routing.Op.readied Needle.shield h
  apply Routing.Op.recover (n:=n) Needle.shield a
  · intro i l
    change (140453:Nat).testBit i=block (19+n) z (-19+↑i)
    rw [block,show (-19+(i:Int)+↑(19+n:Nat)).toNat=n+i by omega]
    exact cmd ⟨i,l⟩
  intro i l u
  let j := (i+↑n).toNat
  have g : j<n := by unfold j;omega
  rw [b _ u,v _ l u]
  have c := ((pack (19+n) z (n+26)).after 13 (m:=n) (by omega)) j g
  change block n w i=run _ 13 (i+13-19)
  rw [show i+13-19= -(↑(19+n:Nat):Int)+13+↑j by unfold j;omega]
  exact (data ⟨j,g⟩).symm.trans c

theorem pins {x y : Row}
    (h : LeftEq x (Needle.op.load (Needle.op.load
      (Needle.op.load ((Dense.cmd 136046).load y))))) :
    Pins x 76 (block 76 20241468566986483538029) := by
  have c : LeftEq ((Dense.cmd 136046).load y) ((Dense.cmd 136046).load y) := fun _ _ => rfl
  have b : LeftEq (Needle.op.load ((Dense.cmd 136046).load y))
      (Needle.op.load ((Dense.cmd 136046).load y)) := fun _ _ => rfl
  have a : LeftEq (Needle.op.load (Needle.op.load ((Dense.cmd 136046).load y)))
      (Needle.op.load (Needle.op.load ((Dense.cmd 136046).load y))) := fun _ _ => rfl
  apply invert (n:=57) (w:=38607537397351499) h _ (by decide +kernel) (by decide +kernel)
  apply invert (n:=38) (w:=73638026256) a _ (by decide +kernel) (by decide +kernel)
  apply invert (n:=19) (w:=136046) b _ (by decide +kernel) (by decide +kernel)
  have e := (Routing.Op.readied (Dense.shielded (by decide +kernel : Dense.safe 136046=true)) c).1
  intro i l u
  let j := (i+19).toNat
  have f := e j (show j<19 by unfold j;omega)
  change (136046:Nat).testBit j=(_ : Row) (-19+↑j) at f
  rw [show -19+(j:Int)=i by unfold j;omega] at f
  exact f.symm

theorem source {x y : Row} (k : Nat) (b : LeftEq x (Cadence.load (gate k) y)) :
    Has x (-76) 76 20241468566986483538029 := by
  let v := Toll.gate (East.flight false (path (gate k) (finish y)))
  have a : LeftEq x (Dense.load (Station.Mode.report.list false) (Drain.card.endTape v)) := b
  let qs := (Station.Mode.report.list false).drop 4
  have p : Station.Mode.report.list false=140453::140453::140453::136046::qs := rfl
  rw [p,Dense.load,Dense.load,Dense.load,Dense.load] at a
  intro i l
  rw [pins a _ (by omega) (by omega)]
  exact pack _ _ _ i l

def ray (i : Nat) : Int := if i<4 then -69 else -70
def word (i : Nat) := [true,true,false,true,true,false,true,true][i]?.getD false

theorem real {x : Row} (h : initial gate x) (k i : Nat) (b : i<8) :
    Ruler.frame (run x (524288*k)) (7+i) (ray i)=word i := by
  have e := source k ((runs h k).base.trans (controller.assembled gate k))
  have d : ∀j : Fin 8,(evolve 20241468566986483538029 (7+j.val)).testBit
      (ray j.val+76).toNat=word j.val := by decide +kernel
  let j := (ray i+76).toNat
  have q : ray i= -69 ∨ ray i= -70 := by rw [ray];split <;> simp
  have u := (e.after (7+i) (m:=8) (by omega)) j (by unfold j;omega)
  rw [Ruler.frame,show ray i+↑(7+i:Nat)= -76+↑(7+i:Nat)+↑j by unfold j;omega]
  exact u.symm.trans (d ⟨i,b⟩)

def seen (g : Bits) (t : Nat) := ∀i : Nat,i<8 → g (t+i)=word i

theorem twice (f : Nat → Int) (x : Row) (t : Nat) (h : seen (Needle.sample f x) t) :
    (∃u,t<u ∧ u≤t+4 ∧ Needle.jump f u) ∧
    (∃v,t+3<v ∧ v≤t+7 ∧ Needle.jump f v) := by
  constructor
  · exact Needle.necessary f x t true (fun i => (h i.val (by omega)).trans
      ((by decide : ∀j : Fin 5, word j.val=Needle.half true j.val) i))
  apply Needle.necessary f x (t+3) true
  intro i
  rw [Nat.add_assoc,h _ (by omega)]
  exact (by decide : ∀j : Fin 5, word (3+j.val)=Needle.half true j.val) i

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Drop
