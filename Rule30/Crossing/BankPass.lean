import Rule30.Crossing.BankTape

/-!
One autonomous pass through arbitrary preloaded pairs. Each pair is
read at tick 5 relative to its round. The write at tick 28 uses the
incoming state, leaves one chosen target intact, and supplies both
bits of the state for the following round. After the last pair a
repeating instruction continues to relay values every 14 ticks.
-/
namespace Rule30.PhaseReader.Memory.Route.Banks
open Packet Plan.Packed Routing Strip
open Switch (Pair stage deliver)

def Ready (x : Row) (s : Pair) (ps : List Pair) :=
  Same x (tape ps) 0 ∧ Switch.bank x s.1 s.2

def route (s p : Pair) := update s.1 s.2 p.1 p.2
def send (s : Pair) : List Pair → Pair
  | [] => s
  | p::ps => send (route s p) ps

def altered (s p : Pair) (d e f : Bool) :=
  update s.1 (Switch.payload s.2 d e f) p.1 p.2

variable {x : Row} {s p : Pair} {ps : List Pair}

theorem init (u v : Bool) (ps : List Pair) : Ready (seed u v ps) (u,v) ps := by
  refine ⟨fun _ hi => if_pos hi,?_⟩
  intro i _
  rw [seed,if_neg (by omega),show (0+(i:Int)).toNat=i by omega]

theorem Ready.cells (h : Ready x s ps) :
    x 0 = s.1 ∧ x 4 = s.2 := ⟨h.2.cells.1,h.2.cells.2.2.2.2.1⟩

theorem Ready.input (h : Ready x s (p::ps)) :
    Switch.bank (atSite (front x 5) (-42)) p.1 p.2 :=
  preloaded (supply (a:=p.1) (b:=p.2) (ps:=ps) h.1).1

theorem Ready.diagnostic (h : Ready x s (p::ps)) (d e f : Bool) :
    Switch.bank (atSite (front (Switch.result x d e f) 2) (-42)) p.1 p.2 ∧
    Ready (deliver x d e f) (altered s p d e f) ps := by
  obtain ⟨a,b⟩ := supply (a:=p.1) (b:=p.2) (ps:=ps) h.1
  exact ⟨armed a h.2 d e f,fun i hi => (restored a h.2 d e f i hi).symm.trans (b i hi),
    delivered a h.2 d e f⟩

theorem Ready.next (h : Ready x s (p::ps)) : Ready (Switch.block.turn x) (route s p) ps := by
  have e := (h.diagnostic false false false).2
  rw [Switch.ordinary,show altered s p false false false = route s p by
    simp [altered,Switch.payload,route]] at e
  exact e

theorem Ready.read (h : Ready x s ps) :
    run x 1 5 = !s.2 ∧ run x 2 4 = !s.2 ∧ run x 3 3 = (s.1 ^^ s.2) := by
  have z := h.2.writes false false false
  have eq (y : Row) (j : Int) : Switch.tap y j false = y := by funext i;simp [Switch.tap]
  simp only [Switch.result,Switch.read,Switch.receive,Switch.send,eq,← combine,
    Bool.xor_false] at z
  exact ⟨z.1,z.2.1,z.2.2.1⟩

theorem send_append (s : Pair) (as bs : List Pair) :
    send s (as ++ bs) = send (send s as) bs := by
  induction as generalizing s with
  | nil => rfl
  | cons p as ih => exact ih _

theorem Ready.pass (as : List Pair) (h : Ready x s (as ++ ps)) :
    Ready (stage x as.length) (send s as) ps := by
  induction as generalizing x s with
  | nil => rw [List.length_nil,Switch.stage_zero];exact h
  | cons p as ih =>
    rw [List.length_cons,show as.length+1 = 1+as.length by omega,Switch.stage_add,
      show stage x 1=Switch.block.turn x by
        rw [show (1:Nat)=0+1 by decide,Switch.stage_step,Switch.stage_zero]]
    exact ih (Ready.next h)

theorem reached (u v : Bool) (as ps : List Pair) :
    Ready (stage (seed u v (as++ps)) as.length) (send (u,v) as) ps :=
  Ready.pass as (init _ _ _)

theorem ongoing (u v : Bool) (ps : List Pair) (n : Nat) :
    waiting (shift (stage (seed u v ps) ps.length) n) (idle (send (u,v) ps) n) :=
  waiting.all (by simpa [Ready,waiting] using reached u v ps []) n

/-- Independent of the incoming state, the two destination rays
show the prescribed bits at tick 5. At tick 28 exactly the selected
coordinate is eligible to change. Both outputs are read at tick 31. -/
theorem physical (h : Ready x s (p::ps)) :
    let t := route s p
    run x 5 (-37) = p.1 ∧ run x 5 (-33) = p.2 ∧
    run x 28 (-14) = t.1 ∧ run x 28 (-10) = t.2 ∧
    run x 31 (-11) = (t.1 ^^ t.2) := by
  have r := h.next.read.2.2
  have eq : run (Switch.block.turn x) 3 3 = run x 31 (-11) := by
    rw [Connect.turn_eq]
    change front (atSite (front x 28) (-42)) 3 0 = _
    rw [Connect.local_eq,← combine]
    rfl
  rw [eq] at r
  have z := h.input.cells
  exact ⟨z.1,z.2.2.2.2.1,h.next.cells.1,h.next.cells.2,r⟩

theorem address (u v : Bool) (as : List Pair) (p : Pair) (ps : List Pair) :
    let x := seed u v (as++p::ps)
    let n := as.length
    let i := -14*(n:Int)
    let t := route (send (u,v) as) p
    run x (28*n+5) (i-37) = p.1 ∧ run x (28*n+5) (i-33) = p.2 ∧
    run x (28*n+28) (i-14) = t.1 ∧ run x (28*n+28) (i-10) = t.2 ∧
    run x (28*n+31) (i-11) = (t.1 ^^ t.2) := by
  have q := physical (reached u v as (p::ps))
  have eq (y : Row) (k t : Nat) (j : Int) :
      run (stage y k) t j = run y (28*k+t) (-14*k+j) := by
    have r : run (stage y k) t j = front (stage y k) t (j-t) := by
      rw [front,show j-(t:Int)+t=j by omega]
    rw [r,stage,Connect.local_eq,← combine,atSite,front]
    congr 1;omega
  simp only [eq] at q
  simpa [Int.sub_eq_add_neg] using q

end Rule30.PhaseReader.Memory.Route.Banks
