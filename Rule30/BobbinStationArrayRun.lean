import Rule30.BobbinStationArrayCode

/-!
Each input bit appears at a control site. The evolving row writes
the new parity. The answer from each instruction can independently
redirect the terminal decision when varied in a separate experiment.
-/
namespace Rule30.Quad.Command.BobbinStation.Bank
open Stream (wire)
open Fresh (assign)
open Motion (Tape)
set_option Elab.async false
set_option maxHeartbeats 1200000

def outputs (b : Bool) : List Bool → List Bool
  | [] => []
  | d::s => (b ^^ d)::outputs (b ^^ d) s

def remaining (v : List Bool) := 264+v.length*272

variable {x : Row} {w : Tape} {b : Bool}
variable (s u v : List Bool) (p q d : Bool)

theorem append (a : Bool) : fold a (u++v)=fold (fold a u) v := by
  simp [fold,List.foldl_append]

theorem single (a : Bool) : fold a (u++[d])=(fold a u ^^ d) := by
  rw [append]
  rfl

theorem invert (a : Bool) : fold (!a) s=(!(fold a s)) := by
  induction s generalizing a with
  | nil => rfl
  | cons e s ih =>
    change fold ((!a) ^^ e) s=(!fold (a ^^ e) s)
    rw [show ((!a) ^^ e)=(!(a ^^ e)) by cases a <;> cases e <;> rfl,ih]

theorem outputs_append (a : Bool) :
    outputs a (u++v)=outputs a u++outputs (fold a u) v := by
  induction u generalizing a with
  | nil => rfl
  | cons e u ih =>
    rw [List.cons_append,outputs,outputs,List.cons_append,ih]
    rfl

theorem outputs_length (a : Bool) : (outputs a s).length=s.length := by
  induction s generalizing a with
  | nil => rfl
  | cons e s ih => rw [outputs,List.length_cons,List.length_cons,ih]

/-- The running outputs range over every bit vector of every length. -/
theorem independent (a : Bool) (ys : List Bool) :
    ∃ ds, ds.length=ys.length ∧ outputs a ds=ys := by
  induction ys generalizing a with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons z ys ih =>
    obtain ⟨ds,eq,h⟩ := ih z
    refine ⟨(a ^^ z)::ds,by simp [eq],?_⟩
    rw [outputs,show (a ^^ (a ^^ z))=z by cases a <;> cases z <;> rfl,h]

private theorem pure : Stream.Pure (ops s) := by
  intro o h
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp h
  cases e
  · exact Or.inl rfl
  exact Or.inr rfl

private theorem logic (a c : Bool) : apply (opcode d) a c=(a ^^ d) := by
  cases d <;> cases a <;> rfl

private theorem flags (a : Bool) : Stream.flag a (ops s)=fold a s := by
  induction s generalizing a with
  | nil => rfl
  | cons e s ih =>
    rw [ops,List.map_cons,Stream.flag,logic]
    exact ih _

theorem runList (h : Input x (wire (ops s) w) b) :
    Input (run x (s.length*272)) w (fold b s) := by
  have z := Stream.carry (pure s) h
  rw [countOps,flags] at z
  exact z

theorem running :
    Input (run (row (u++v) p q) (time u)) (program (ops v)) (value u p q) := by
  have h := linked (u++v) p q
  have e : ops (u++v)=ops u++ops v := List.map_append
  rw [program,e,Stream.linked] at h
  rw [time,run_add]
  exact runList u h

theorem ready :
    Input (run (row (u++d::v) p q) (time u))
      (controller (opcode d) (program (ops v))) (value u p q) :=
  running u (d::v) p q

theorem reads :
    let x := row (u++d::v) p q
    run x (time u) (-29)=d ∧ run x (issued u) 1=value (u++[d]) p q ∧
    Read (run x (issued u)) (program (ops v)) := by
  have h := ready u v p q d
  have c : (signal (opcode d) (value u p q)).testBit 4=d := by
    cases d <;> cases value u p q <;> decide +kernel
  have a := h.run8
  rw [logic] at a
  dsimp only
  rw [issued,run_add,value,single]
  exact ⟨(h.signal 4 (by decide)).symm.trans c,a.2,a.1⟩

theorem done :
    Input (run (row s p q) (time s)) stop (value s p q) := by
  rw [time,run_add]
  exact runList s (linked s p q)

theorem ordinary (t : Nat) :
    Pair.detector.fires (run (row s p q) t) ↔ t=time s ∧ value s p q=false := by
  rw [alarm (initial s p q).1 (cleanOps s),size,(done s p q).data]
  simp

theorem duration :
    issued u+remaining v=time (u++d::v) := by
  rw [issued,remaining,time,time,List.length_append,List.length_cons]
  omega

theorem control (a : Bool) :
    let y := assign (run (row (u++d::v) p q) (issued u)) 1 a
    Input (run y (remaining v)) stop (fold a v) ∧
    (Pair.detector.fires (run y (remaining v)) ↔ fold a v=false) := by
  have h := (reads u v p q d).2.2
  have e := runList v (w:=stop) (h.sent a)
  rw [←run_add] at e
  refine ⟨e,?_⟩
  change Input _ (controller .erase stripe) _ at e
  dsimp only [remaining]
  rw [Pair.detector,e.watch]
  simp

theorem reversed :
    let y := assign (run (row (u++d::v) p q) (issued u)) 1 (!value (u++[d]) p q)
    Pair.detector.fires (run y (remaining v)) ↔ value (u++d::v) p q=true := by
  have e : value (u++d::v) p q=fold (value (u++[d]) p q) v := by
    rw [value,value,←append,List.append_assoc,List.singleton_append]
  dsimp only
  rw [e,(control u v p q d _).2,invert]
  simp

end Rule30.Quad.Command.BobbinStation.Bank
