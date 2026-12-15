import Rule30.TwoSixValveALUFlow

/-!
Use the original instruction-level continuation with the physical
digit sweep. Every checkpoint of this controller is an ordinary
Rule 30 row of the same finite installation. The strip observer
and early destination clock therefore apply without retiming.
-/
namespace Rule30.Two.Six.Valve.ALU
open Ray (Table Label)
open Ray.Field (Board)
open Log (Entry Loaded Holds labels address)

variable {m : Nat}

def runPlan (c : Plan m) (u : Board) :=
  let r := c.pick u
  let t := continueAt u c.address c.elapsed (Log.target 6) 6
  let b := Log.send t (Ray.ROM.length m) (List.replicate r.1.val 6)
  flow b (Ray.ROM.length m) r.2 0 (c.count-c.width) c.width

def dispatch (s : Board) := runPlan (plan s (Log.arity s)) (signal s (Log.arity s))

variable {p : Table m} {s : Board} {z : Entry m}

theorem following (h : Loaded s p z) (r : Head s) (q : Label m) (mode : Mode) :
    let c := plan s m
    let o := Ray.ROM.length m
    let b := Log.send (Log.write s o 6) o (List.replicate q.val 6)
    flow b o mode 0 (c.count-c.width) c.width=Log.flow b o mode 0 (c.count-c.width) c.width := by
  obtain ⟨w,_,a⟩ := h.data.old
  let v := w++labels z.1
  let o := Ray.ROM.length m
  have g : Holds s o (v++z.2) := by rw [List.append_assoc];exact a
  have f := g.sent (Log.label_legal q)
  obtain ⟨k,_,_,t⟩ := f.time
  have b : Head (Log.send s o (labels q)) := by rw [t];exact r.after g.good _
  have l : 10≤address o (v++z.2++labels q).length := by
    have x : 3≤Ray.ROM.span m := by unfold Ray.ROM.span;omega
    have y := Nat.mul_le_mul_right (m+1) x
    have u := h.data.ok.1
    simp only [o,v,address,Ray.ROM.length,labels,List.length_append,List.length_replicate]
    omega
  have e := flow_eq f.result h.data.ok.2 (by decide : 0<6) mode b l
  rw [labels,List.replicate_succ,Log.send_cons] at e
  dsimp only
  rw [info h]
  simp only [show Log.limit s (Ray.ROM.length m)=(v++z.2).length from g.limit,
    List.length_append,Nat.add_sub_cancel]
  exact e

theorem dispatch_eq (h : Loaded s p z) (r : Head s) : dispatch s=Valve.dispatch s := by
  rw [dispatch,Valve.dispatch,h.arity,runPlan,Plan.run,continued h r]
  exact following h r _ _

variable (p : Table m) (c : Ray.State m) (n : Nat)

theorem advance : dispatch (here p c n)=here p c (n+1) := by
  rw [dispatch_eq (ready p c n) (available p c n),Valve.advance]

def step (w : List Bool) (n : Nat) := iterateSource dispatch (boot w) n

theorem trace : step (Log.input p c) n=here p c n := by
  induction n with
  | zero => simp only [step,here,orbit,iterateSource]
  | succ n ih =>
    unfold step at ih ⊢
    rw [Log.next_step,ih,advance]

theorem stream :
    let s := step (Log.input p c) n
    let u := iterateSource (Two.step p) c n
    let z := Log.current s (Ray.ROM.length m) m
    Log.arity s=m ∧ Ray.ROM.decode s.read m=p ∧ z.1=u.pc ∧
      Six.data z.2=digit (Prime.pack u.x u.y) ∧ z.2.length=c.x+c.y+1+n ∧
      (signal s m).row (-2)=value u (Ray.selects (p u.pc)) := by
  rw [trace]
  have h := ready p c n
  dsimp only
  rw [h.data.read]
  obtain ⟨a,b,_,l⟩ := Finite.record p c n
  exact ⟨h.arity,h.table,a,b,l,actual p c n⟩

theorem equivalent : Halts (Two.step p) (Two.stopped p) c ↔
    ∃ n, Log.halt (step (Log.input p c) n) := by
  rw [Finite.equivalent]
  apply exists_congr
  intro i
  rw [trace,(ready p c i).halt]

end Rule30.Two.Six.Valve.ALU
