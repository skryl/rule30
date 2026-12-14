import Rule30.CollisionBank

/-! A raw cell written by an earlier read chooses between two disjoint
inputs to the next one. Every table can be observed at its own boundary.
The two fields are physically independent even when the lookup directions
were chosen by a long prefix of earlier tables. -/
namespace Rule30.Collision.Branch
open Packet Plan.Packed Ruler Cmd
open Chain (Pair)

def follow (d : Bool) : List Record → Bool
  | [] => d
  | r::rs => follow (r.read d) rs

def travel (d : Bool) : List Record → Nat
  | [] => 0
  | r::rs => 216 + (if r.read d then 1020*r.weight else 900*r.weight) +
      travel (r.read d) rs

theorem before (d : Bool) (rs : List Record) :
    result d (steps rs)=follow d rs ∧ duration d (steps rs)=travel d rs := by
  induction rs generalizing d with
  | nil => exact ⟨rfl,rfl⟩
  | cons r rs ih =>
    obtain ⟨a,b,_⟩ := repeated (r.read d) (5*r.weight) (steps rs)
    rw [show steps (r::rs)=table r.low r.high::(List.replicate (5*r.weight) lag++steps rs) by
      simp [steps,stage,List.append_assoc],result,duration,units,
      show out (table r.low r.high) d=r.read d by rfl,a,b,(ih _).1,(ih _).2,follow,travel]
    exact ⟨rfl,by split <;> omega⟩

theorem along (rs ss : List Record) : route (rs++ss)=steps rs++route ss := by
  simp [route,steps,List.flatMap_append,List.append_assoc]

theorem span_add (rs ss : List Record) : span (rs++ss)=cells (steps rs)+span ss := by
  rw [span,along,cells_add,span]

def timeout (k : Nat) (d : Bool) (rs : List Record) := 192+240*k+travel d rs

/-- Every prefix on the very same orbit. The earlier reads determine the
register presented to the remaining tables. -/
theorem checkpoint (a b : List Pair) (d : Bool) (rs ss : List Record) (v : List Bool)
    (quiet : Dark a) :
    let w := a++(true,d)::b
    let t := timeout a.length d rs
    let y := run (load w (rs++ss) v) t
    let j := front w.length (rs++ss)+↑(span ss)+↑t
    Tape y j (store w.length (rs++ss) v) (route ss) ∧
      Has y j 16 (trit.state (state (follow d rs))) := by
  obtain ⟨h,m⟩ := branch a b d (rs++ss) v quiet
  have rest := route_quiet (rs++ss)
  rw [along] at h rest
  obtain ⟨r,g⟩ := execute (cs:=steps rs) (ds:=route ss) h (off _ _ _) rest m
  obtain ⟨u,z⟩ := before d rs
  rw [u] at g
  let j := front (a++(true,d)::b).length (rs++ss)
  have site : j+↑(span (rs++ss))+↑(192+240*a.length:Nat)+↑(duration d (steps rs))-↑(cells (steps rs))=
      j+↑(span ss)+↑(timeout a.length d rs) := by rw [span_add,timeout];omega
  rw [← run_add,site,z] at r g
  exact ⟨r,g⟩

theorem raw {x : Row} {j : Int} {d : Bool} (h : Has x j 16 (trit.state (state d))) :
    x (j+9)=d ∧ x (j+14)=false := by
  have a := h 9 (by decide)
  have b := h 14 (by decide)
  cases d <;> exact ⟨a.symm,b.symm⟩

/-- One register bit controls a physical lookup, writes the answer
and leaves the entire unprocessed tape intact. Both writes are into
cells of the table that just supplied the answer. -/
theorem read {x : Row} {j : Int} {w : List Pair} {cs : List Cmd} {d lo hi : Bool}
    (h : Tape x j w (table lo hi::cs)) (o : Chain.quietTape w) (rest : Quiet cs)
    (m : Has x j 16 (trit.state (state d))) :
    let y := run x 216
    x (j+9)=d ∧ x (j-317)=true ∧ x (j-312)=true ∧
    y (j-101)=(if d then hi else lo) ∧ y (j-96)=false ∧
    Has y (j-110) 16 (trit.state (state (if d then hi else lo))) ∧
    Tape y (j-110) w cs := by
  obtain ⟨z,k⟩ := next h o (rest.cons rfl) m
  have eq : j+↑(12*units (table lo hi) d)-width (table lo hi)=j-110 := by
    rw [units,width];omega
  rw [eq] at z k
  have a := raw k
  have u := h.1 9 (by rw [width]; decide)
  have v := h.1 14 (by rw [width]; decide)
  rw [width,show j-↑(326:Nat)+↑(9:Nat)=j-317 by omega] at u
  rw [width,show j-↑(326:Nat)+↑(14:Nat)=j-312 by omega] at v
  rw [show j-110+9=j-101 by omega,show j-110+14=j-96 by omega] at a
  refine ⟨(raw m).1,?_,?_,a.1,a.2,k,z⟩
  · cases lo <;> cases hi <;> exact u.symm
  · cases lo <;> cases hi <;> exact v.symm

theorem handoff (a b : List Pair) (d : Bool) (rs ss : List Record)
    (r : Record) (v : List Bool) (quiet : Dark a) :
    let w := a++(true,d)::b
    let x := load w (rs++r::ss) v
    let t := timeout a.length d rs
    let j := front w.length (rs++r::ss)+↑(span (r::ss))+↑t
    let seen := follow d rs
    run x t (j+9)=seen ∧ run x t (j-317)=true ∧ run x t (j-312)=true ∧
      run x (t+216) (j-101)=r.read seen ∧ run x (t+216) (j-96)=false ∧
      Has (run x (t+216)) (j-110) 16 (trit.state (state (r.read seen))) ∧
      Tape (run x (t+216)) (j-110) (store w.length (rs++r::ss) v)
        (List.replicate (5*r.weight) lag++route ss) := by
  obtain ⟨h,m⟩ := checkpoint a b d rs (r::ss) v quiet
  have q := route_quiet (r::ss)
  have eq : route (r::ss)=table r.low r.high::(List.replicate (5*r.weight) lag++route ss) := by
    simp [route,steps,stage,List.append_assoc]
  rw [eq] at h q
  dsimp only
  rw [run_add _ _ 216]
  exact read h (off _ _ _) q.tail m

/-- This is the physical location of a table before any command runs.
The two independent input fields are described by `independent`. -/
theorem field (w : List Pair) (rs ss : List Record) (r : Record) (v : List Bool) :
    Has (load w (rs++r::ss) v)
      (front w.length (rs++r::ss)+↑(span (r::ss))-326) 326 (code (table r.low r.high)) := by
  let x := load w (rs++r::ss) v
  have h : Tape x (endp w.length (rs++r::ss)) (store w.length (rs++r::ss) v)
      (requests w++route (rs++r::ss)) := prepare _ _ _
  rw [along,← List.append_assoc] at h
  have k := cut (requests w++steps rs) (route (r::ss)) h
  rw [cells_add,request_cells,endp,span_add,
    show front w.length (rs++r::ss)+↑(cells (steps rs)+span (r::ss))+372*↑w.length-
      ↑(372*w.length+cells (steps rs))=front w.length (rs++r::ss)+↑(span (r::ss)) by omega] at k
  rw [show route (r::ss)=table r.low r.high::(List.replicate (5*r.weight) lag++route ss) by
    simp [route,steps,stage,List.append_assoc]] at k
  exact k.1

end Rule30.Collision.Branch
