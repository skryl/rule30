import Rule30.RecurrentFold

/-!
Two new pair shapes from the recurring background. One is preloaded
with 10 and one with 11. A physical gate first selects one site.
A second pass on the same rays inverts the low write. This low
result will control the next pair.
-/
namespace Rule30.Recurrent.Append
open Rule30.Packet Line

/-- False denotes a pair of complementary outputs. True denotes a
pair of equal outputs. -/
def rounds (b : Bool) : Nat := if b then 25 else 87
def part (b : Bool) : Nat := if b then 1 else 7
def start (b : Bool) (v : Bool) : Nat := if b then (if v then 88 else 71)
  else (if v then 84 else 62)

def slot (b v : Bool) : Int := ↑(start b v)-19*(rounds b:Int)
def stop (b : Bool) := 13*rounds b+(part b+1)
def priorWrite (b g : Bool) := (g,b ^^ g)
def result (b g : Bool) := (!g,b ^^ g)
def readout (x : Row) (b : Bool) := (x (slot b false),x (slot b true))

private theorem pre (b : Bool) :
    (ground (slot b false),ground (slot b true)) = (true,b) := by decide +revert +kernel

def phase (b g : Bool) := advance (signal g) (rounds b)

private def value (b g : Bool) (k : Nat) :=
  let z := Packet.evolve (word (phase b g)) k
  (z.testBit (start b false), z.testBit (start b true))

private theorem verified (b g : Bool) :
    value b g (part b) = priorWrite b g ∧
    value b g (part b+1) = result b g := by decide +revert +kernel

theorem frame_right (x : Row) (k t : Nat) (z : Int) :
    Ruler.frame x (13*k+t) (z-19*(k:Int)) = Ruler.frame (frame x k) t z := by
  unfold Ruler.frame frame
  rw [translate,← run_add]
  congr 1
  omega

theorem sample {b g : Bool} {x : Row} (h : Ready x (phase b g)) (k : Nat) (le : k ≤ part b+1) :
    (Ruler.frame x k (start b false),Ruler.frame x k (start b true)) = value b g k := by
  have f := h.data.after (m:=102-2*k) k (by cases b <;> simp [part] at le <;> omega)
  have e (v : Bool) : start b v < 102-2*k := by
    cases b <;> cases v <;> simp [part,start] at * <;> omega
  rw [value,f _ (e false),f _ (e true)]
  unfold Ruler.frame
  rw [Int.zero_add,Int.add_comm (k:Int),Int.add_comm (k:Int)]

variable {x : Row} {g : Bool}

theorem preloads (h : Ready x (signal g)) (b : Bool) :
    readout x b = (true,b) := by
  rw [readout,h.base _ (by cases b <;> decide),h.base _ (by cases b <;> decide)]
  exact pre _

theorem first_visit (h : Ready x (signal g)) (b : Bool) :
    readout (Ruler.frame x (13*rounds b+part b)) b = priorWrite b g := by
  rw [readout,slot,slot,frame_right,frame_right]
  exact (sample (b:=b) (g:=g) (h.after _) _ (by omega)).trans (verified _ _).1

theorem second_visit (h : Ready x (signal g)) (b : Bool) :
    readout (Ruler.frame x (stop b)) b = result b g := by
  rw [readout,slot,slot,stop,frame_right,frame_right]
  exact (sample (b:=b) (g:=g) (h.after _) _ (Nat.le_refl _)).trans (verified _ _).2

theorem reroute (h : Ready x (signal g)) (b e : Bool) :
    Ready (fun i => run (Far.emit x e) (13*rounds b-4) (i-6*(rounds b:Int)))
      (phase b (g ^^ e)) := by
  have n : 20 ≤ rounds b := by cases b <;> decide
  cases e
  · have eq : (fun i => run (Far.emit x false) (13*rounds b-4) (i-6*(rounds b:Int))) =
        frame x (rounds b) := by
      funext i
      change run (run x 4) _ _ = _
      rw [← run_add,show 4+(13*rounds b-4)=13*rounds b by omega]
      rfl
    rw [eq,Bool.xor_false]
    exact h.after _
  · have r := (Recurrent.rewrite h false).after (rounds b-20)
    have z : advance (signal g) (rounds b-20) = phase b (g ^^ true) := by
      cases b <;> cases g <;> rfl
    rw [phase] at z
    rw [phase,← z]
    have eq : (fun i => run (Far.emit x true) (13*rounds b-4) (i-6*(rounds b:Int))) =
        frame (fun i => run (probe false x) 256 (i-120)) (rounds b-20) := by
      funext i
      change run (probe false x) _ _ = _
      rw [frame,translate,← run_add]
      congr 1 <;> omega
    rw [eq]
    exact r

/-- Change only the physical selecting gate at tick four. -/
theorem selected (h : Ready x (signal g)) (b e : Bool) (k : Nat) (u : k ≤ part b+1) :
    let z := run (Far.emit x e) (13*rounds b-4+k)
    (z (slot b false+↑(13*rounds b+k)), z (slot b true+↑(13*rounds b+k))) =
      value b (g ^^ e) k := by
  have a := sample (reroute h b e) k u
  dsimp only
  simp only [Ruler.frame,translate,← run_add] at a
  rw [← a]
  unfold slot
  rw [show ↑(start b false)-19*(rounds b:Int)+↑(13*rounds b+k)=
        ↑(start b false)+(k:Int)-6*(rounds b:Int) by omega,
      show ↑(start b true)-19*(rounds b:Int)+↑(13*rounds b+k)=
        ↑(start b true)+(k:Int)-6*(rounds b:Int) by omega]

theorem altered (h : Ready x (signal g)) (b e : Bool) :
    let z := run (Far.emit x e) (stop b-4)
    (z (slot b false+↑(stop b)),z (slot b true+↑(stop b))) = result b (g ^^ e) := by
  have n : 20 ≤ rounds b := by cases b <;> decide
  dsimp only
  rw [show stop b-4=13*rounds b-4+(part b+1) by unfold stop;omega]
  exact (selected h b e _ (Nat.le_refl _)).trans (verified _ _).2

end Rule30.Recurrent.Append
