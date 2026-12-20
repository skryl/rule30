import Rule30.LampStopBankDualCheck

/-!
Transfer a retained-marker read and one-cell edit from the
finite plate calculation to an arbitrary infinite source row.
Both continuations get the same remaining stock.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Wheel.Survive
open HiddenFollow.Phase (cleared)
open HiddenTile (Strip)
open HiddenTile.Fir (view)
open Ruler (frame)
open Packet (Has evolve)
set_option Elab.async false
set_option maxHeartbeats 2200000

variable {x w : Row} {j : Int} {b d : Bool} {i : Fin 4}

def changed (x : Row) (j : Int) := Edit.flip (run x 77) (j-10)

theorem read (a : Edge x j .b i)
    (u : Strip x (j-1194) 1194 (plate (part d))) :
    Strip (run x 77) (j-1117) (width d i) (pivot d i) := by
  let n := Lane.b.offset i
  let s := Lane.b.state i
  have l : n≤77 := (by decide : ∀i,Lane.b.offset i≤77) i
  have v := verified (part d) i
  rw [check,Bool.and_eq_true,Bool.and_eq_true] at v
  have src : (part d).src=.b := by cases d <;> rfl
  have w := (layers v.1.1 (by rw [src];exact a.1) u).1
  rw [src] at w
  have f : Has (view (frame x n) (j-1194)) 0 1194
      (layer (part d) (plate (part d)) n) := by
    intro k h
    rw [view,Int.zero_add]
    exact (w k h).symm
  have g : Has (view (frame x n) (j-1194)) (0+↑(1194:Nat)) s.width s.code := by
    intro k h
    rw [view,show j-1194+(0+↑(1194:Nat)+↑k)=j+↑k by omega]
    exact (a.2.1 k h).symm
  have c := seen d i
  simp only [before,Bool.and_eq_true] at c
  have p := c.1
  unfold seed at p
  rw [src] at p
  have z := ((TagRelay.Sixteen.Ending.begin (f.append g)).advance p).1
  rw [HiddenFollow.Phase.Tap.plane,←Ruler.add,show n+(77-Lane.b.offset i)=77 by
    unfold n at *;omega] at z
  intro k h
  have e := z k h
  rw [view,frame,show j-1194+(0+↑k)+↑(77:Nat)=j-1117+↑k by omega] at e
  exact e.symm

theorem visible (h : Strip x (j-1117) (width d i) (pivot d i)) :
    x (j-10)=(d && !i.val.testBit 1) := by
  have g := seen d i
  simp only [before,Bool.and_eq_true,decide_eq_true_eq] at g
  rw [show j-10=j-1117+↑(1107:Nat) by omega,h _ g.2.1,g.2.2]

theorem write (h : Strip x (j-1117) (width true (index b)) (pivot true (index b))) :
    Strip (Edit.flip x (j-10)) (j-1117) (width true (index b))
      (edited (pivot true (index b))) := by
  rw [Edit.flip,visible h,show (true && !(index b).val.testBit 1)=true by cases b <;> rfl,
    show j-10=j-1117+↑(1107:Nat) by omega]
  exact HiddenTile.Cascade.edit h _ _

theorem onward (h : Strip x j (width true (index b)) (edited (pivot true (index b)))) :
    HiddenFollow.Phase.Bridge.Arrival x j 94 (Lane.c.state (index b)) (elapsed b) := by
  have f : Has (view x j) 0 (width true (index b)) (edited (pivot true (index b))) := by
    intro k h'
    rw [view,Int.zero_add]
    exact (h k h').symm
  have g := flipped b
  simp only [after,Bool.and_eq_true] at g
  obtain ⟨a,e⟩ := (TagRelay.Sixteen.Ending.begin f).advance g.2
  rw [HiddenFollow.Phase.Tap.plane] at a
  refine ⟨?_,?_,(by decide : ∀b,(94+elapsed b)%34=(Lane.c.state (index b)).phase%34) b⟩
  · intro k l
    refine ⟨evolve (edited (pivot true (index b))) k,?_,cleared g.1 l⟩
    intro r u
    have w := e k l r u
    rw [HiddenFollow.Phase.Tap.plane] at w
    exact w
  intro r u
  have w := a r u
  rw [Int.zero_add] at w
  exact w.symm

theorem mark (a : Edge x j .b i)
    (h : ∀r,r<j → x r=placePart (part d) j w r) :
    run x 77 (j-10)=(d && !i.val.testBit 1) := by
  apply visible
  apply read a
  intro r l
  rw [h _ (by omega),placePart,load,if_neg (by omega),
    show (j-1194+↑r-(j-1194)).toNat=r by omega]

theorem recover (a : Edge x j .b (index b))
    (h : ∀r,r<j → x r=placePart .second j w r) :
    Edge (run (changed x j) 808) (j-309) .c (index b) ∧
    ∀r,r<j-309 → run (changed x j) 808 r=w r := by
  have u : Strip x (j-1194) 1194 (plate .second) := by
    intro r l
    rw [h _ (by omega),placePart,load,if_neg (by omega),
      show (j-1194+↑r-(j-1194)).toNat=r by omega]
  have s := read (d:=true) a u
  have z := onward (write s)
  have c := move (k:=18) (t:=808) (r:=Lane.c.offset (index b)) z (by decide)
  rw [show j-1117+↑(808:Nat)=j-309 by omega] at c
  refine ⟨c,?_⟩
  have old := traverse (a:=.second) a u (verified _ _)
  rw [show Part.second.cost+Part.second.dst.offset (Part.second.send (index b))=
      77+(808+Lane.c.offset (Part.second.send (index b))) by
      simp only [Part.cost,Part.dst];omega] at old
  have e := move (k:=94) old (by decide)
  rw [show j-1194+↑(77:Nat)=j-1117 by omega] at e
  have g : ∀r,r<j-1117 → changed x j r=run x 77 r := by
    intro r l
    rw [changed,Edit.flip,HiddenTile.Cascade.set,if_neg (by omega)]
  have k := Edit.intact (t:=808) g (p:=94) (fun n l => z.1 n (by unfold elapsed;omega))
    (fun n l => e.1 n (by omega))
  intro r l
  rw [k _ (by omega),←run_add]
  exact (pass (a:=.second) a h).2 r (by simp only [Part.port,Part.cost];omega)

end Rule30.Grid.Revisit.PhaseCounter.Wheel.Survive
