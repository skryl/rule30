import Rule30.GridRevisitPhaseWheelEditRead

/-!
A diagnostic on the ordinary state cells from any instruction.
Only the left member of the adjacent pair is complemented. The
high bit on its right determines whether the rest of the computation
can notice the change. The original western continuation is restored.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Wheel.Edit
open HiddenTile (Strip)
open Ruler (frame)

variable {x w : Row} {j : Int} {i : Fin 4} {op : Op}

theorem first (a : Edge x j .a i)
    (h : ∀r,r<j → x r=placePart .first j w r) :
    run x 117 (j-3)=(!i.val.testBit 0) ∧ run x 117 (j-2)=i.val.testBit 1 ∧
    Edge (run (changed x j) 762) (j-315) .b (port i) ∧
    ∀r,r<j-315 → run (changed x j) 762 r=w r := by
  have u : Strip x (j-1194) 1194 (plate .first) := by
    intro r l
    rw [h _ (by omega),placePart,load,if_neg (by omega),
      show (j-1194+↑r-(j-1194)).toNat=r by omega]
  have s := read a u
  have e := visible s
  have z := onward (write s)
  have d := move (k:=4) (t:=762) (r:=Lane.b.offset (port i)) z (by decide)
  rw [show j-1077+↑(762:Nat)=j-315 by omega] at d
  refine ⟨e.1,e.2,d,?_⟩
  have old := traverse (a:=.first) a u (verified _ _)
  rw [show Part.first.cost+Part.first.dst.offset (Part.first.send i)=
      117+(762+Lane.b.offset (Part.first.send i)) by simp only [Part.cost,Part.dst];omega] at old
  have b := move (k:=160) old (by decide)
  rw [show j-1194+↑(117:Nat)=j-1077 by omega] at b
  have g : ∀r,r<j-1077 → changed x j r=run x 117 r := by
    intro r l
    rw [changed,flip,HiddenTile.Cascade.set,if_neg (by omega)]
  have k := intact (t:=762) g (p:=160) (fun n l => z.1 n (by unfold elapsed;omega))
    (fun n l => b.1 n (by omega))
  intro r l
  rw [k _ (by omega),←run_add]
  exact (pass (a:=.first) a h).2 r (by simp only [Part.port,Part.cost];omega)

theorem slot (a : Edge x j .a i) (h : ∀r,r<j → x r=block op j w r) :
    run x 117 (j-3)=(!i.val.testBit 0) ∧ run x 117 (j-2)=i.val.testBit 1 ∧
    Edge (run (changed x j) 2530) (j-935) .a (op.apply (control i)) ∧
    ∀r,r<j-935 → run (changed x j) 2530 r=w r := by
  unfold block at h
  obtain ⟨f,g,u,b⟩ := first a h
  obtain ⟨c,d⟩ := pass (a:=op.part) (by rw [op.src];exact u) b
  rw [op.dst] at c
  rw [op.port,op.cost,←run_add] at c d
  obtain ⟨e,z⟩ := pass (a:=.third) c d
  rw [show Part.third.port (j-624)=j-935 by simp only [Part.port,Part.cost];omega,
    ←run_add] at e z
  exact ⟨f,g,e,z⟩

def arrival (u : List Op) := 2647*u.length+117
def site (u : List Op) : Int := -935*↑u.length-3
def trial (i : Fin 4) (u : List Op) (op : Op) (v : List Op) :=
  flip (run (Hold.row i (u++op::v)) (arrival u)) (site u)

theorem through (i : Fin 4) (u : List Op) (op : Op) (v : List Op) :
    let z := run (Hold.row i (u++op::v)) (arrival u)
    let d := execute u i
    z (site u)=(!d.val.testBit 0) ∧ z (site u+1)=d.val.testBit 1 ∧
    Hold.Held (run (trial i u op v) (2530+2647*v.length))
      (-(935*↑(u++op::v).length)) (execute (op::v) (control d)) := by
  obtain ⟨a,b⟩ := starts (Hold.program (u++op::v)) 0 i
  conv at b => intro r l; rhs; rw [Hold.program,tape_append]
  obtain ⟨e,s⟩ := flow a b
  rw [Int.zero_sub] at e s
  simp only [tape] at s
  obtain ⟨k,l,y,q⟩ := slot e s
  have g := flow y q
  rw [show -(935*↑u.length)-935-935*↑v.length= -(935*↑(u++op::v).length) by
    rw [List.length_append,List.length_cons];omega,←run_add] at g
  dsimp only
  rw [trial,arrival,site,run_add,show -935*(u.length:Int)= -(935*↑u.length) by omega,
    show -(935*↑u.length)-3+1= -(935*↑u.length)-2 by omega]
  exact ⟨k,l,g⟩

end Rule30.Grid.Revisit.PhaseCounter.Wheel.Edit
