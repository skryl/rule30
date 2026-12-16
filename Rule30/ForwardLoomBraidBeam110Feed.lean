import Rule30.ForwardLoomBraidBeam110Period

/-! A one-tick producer supplies all eight possible triples. The
western program and the eastern exterior are common to every choice
of the four producing cells. -/
namespace Rule30.ForwardLoom.Braid.Beam110
open Routing.Op (LeftEq)
open Scan (rule110)

def Plan.start (p : Plan) (a b c f : Bool) (e : Row) : Row := fun i =>
  if i<0 then producer.load (p.deck 0) i else
    if i<13 then (source a b c f).testBit i.toNat else e i

theorem Plan.launch (p : Plan) (a b c f : Bool) (e : Row) :
    let x := run (p.start a b c f e) 1
    LeftEq x (p.deck 0) ∧ Holds x (generated a b c f) := by
  refine produce (fun i l => if_pos l) ?_
  intro i h
  simp [start,show ¬((i:Int)<0) by omega,show (i:Int)<13 by omega]

theorem Plan.produced (p : Plan) (a b c f : Bool) (e : Row) (k : Nat) :
    let x := run (p.start a b c f e) (1+17*k)
    Data.mk (x (site k+11)) (x (site k+7)) (x (site k+1))=
      p.value (generated a b c f) 0 k := by
  obtain ⟨l,h⟩ := p.launch a b c f e
  rw [run_add]
  exact (p.follow _ _ k l h).2.readout

theorem Plan.allEight (p : Plan) (e : Row) (s : Data) (k : Nat) :
    let x := run (p.start (!s.a) false (!s.b) (!s.c) e) (1+17*k)
    Data.mk (x (site k+11)) (x (site k+7)) (x (site k+1))=p.value s 0 k := by
  have z := p.produced (!s.a) false (!s.b) (!s.c) e k
  rwa [closure] at z

theorem Plan.first (p : Plan) (e : Row) (a b c f : Bool) (u : p.mode 0=.rule) :
    let x := p.start a b c f e
    run x 18 (-2)=rule110 (!(a || b)) (!c) (!f) := by
  have z := congrArg Data.a (p.produced a b c f e 1)
  dsimp only [Plan.value,Mode.step,generated] at z
  rw [show site 1+11= -2 by decide,show 1+17*1=18 by decide,show 0+0=0 by decide,u] at z
  exact z

theorem Plan.queue (p : Plan) (a : Data) (e : Row) (k : Nat)
    (u : p.mode k=.shift) (v : p.mode (k+1)=.shift) (w : p.mode (k+2)=.shift) :
    read (atTurn (p.seed a e) (k+3))=⟨p.tail k,p.tail (k+1),p.tail (k+2)⟩ := by
  rw [(p.runAll a e (k+3)).2.readout,Plan.value,Plan.value,Plan.value]
  simp only [Nat.zero_add,u,v,w,Mode.step,Mode.head]

theorem Plan.ruleAfterQueue (p : Plan) (a : Data) (e : Row) (k : Nat)
    (u : p.mode k=.shift) (v : p.mode (k+1)=.shift) (w : p.mode (k+2)=.shift)
    (q : p.mode (k+3)=.rule) :
    run (p.seed a e) (17*(k+4)) (site (k+4)+11)=
      rule110 (p.tail k) (p.tail (k+1)) (p.tail (k+2)) := by
  have z := congrArg Data.a (p.observe a e (k+4))
  rw [Plan.value,Plan.value,Plan.value,Plan.value] at z
  simp only [Nat.zero_add,u,v,w,q,Mode.step,Mode.head] at z
  exact z

end Rule30.ForwardLoom.Braid.Beam110
