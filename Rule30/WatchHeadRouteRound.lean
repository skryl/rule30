import Rule30.WatchHeadRouteUse

/-!
After 4096 ticks both records have their exact old values again.
A chosen accumulator can take the intermediate value of the record
that changed, and the same two-sweep operation repeats indefinitely.
-/
namespace Rule30.HeadRoute.Pair
open Ruler (frame add)

def again (s : Data) := advance (advance s)
def output (s : Data) : Int := if s.g then -30 else -32
def Start (s : Data) := s.s=true ∧ (s.g=false → s.w=true)

variable {s : Data} {x : Row}

private theorem fields (s : Data) :
    (again s).y=s.y ∧ (again s).s=s.s ∧ (again s).z=s.z ∧
    (again s).w=(s.w ^^ (s.g && (s.y ^^ s.s))) ∧
    (again s).v=(s.v ^^ (s.g && (s.w ^^ (s.s || s.z)))) := by
  obtain ⟨a,b,y,t,z,w,v⟩ := s
  decide +revert +kernel

private theorem lower (s : Data) (off : s.g=false) :
    (emit s ^^ emit (advance s))=(s.w ^^ (if s.s then s.z else s.y)) := by
  obtain ⟨a,b,y,t,z,w,v⟩ := s
  decide +revert +kernel

theorem Start.closed (h : Start s) : Start (again s) := by
  refine ⟨(fields s).2.1.trans h.1,fun p => ?_⟩
  change s.g=false at p
  rw [(fields s).2.2.2.1,p,h.2 p]
  rfl

theorem Config.round (h : Config s x) : Config (again s) (frame x 4096) := by
  rw [show 4096=2048+2048 by decide,add]
  exact h.step.step

/-- Both records and all higher rays are restored. -/
theorem Config.restore (h : Config s x) (j : Int) (u : -29≤j) :
    frame x 4096 j=x j := by
  by_cases p : -27<j
  · exact (h.round.header _ p).trans (h.header _ p).symm
  obtain ⟨y,t,z,_⟩ := h.values
  obtain ⟨a,b,c,_⟩ := h.round.values
  have r : j= -29 ∨ j= -28 ∨ j= -27 := by omega
  rcases r with rfl|rfl|rfl
  · exact c.trans ((fields s).2.2.1.trans z.symm)
  · exact b.trans ((fields s).2.1.trans t.symm)
  exact a.trans ((fields s).1.trans y.symm)

private theorem again_off (s : Data) (off : s.g=false) : again s=s := by
  obtain ⟨a,b,y,t,z,w,v⟩ := s
  decide +revert +kernel

/-- With the low command, S independently selects which original
data bit to XOR into the lower output. The intervening register W
is an optional inversion. The entire state above the output returns. -/
theorem Config.select (h : Config s x) (off : s.g=false) :
    Config s (frame x 4096) ∧
    frame x 4096 (-32)=(x (-32) ^^ (x (-30) ^^
      (if x (-28) then x (-29) else x (-27)))) := by
  refine ⟨again_off s off ▸ h.round,?_⟩
  obtain ⟨y,t,z,w,_⟩ := h.values
  rw [show 4096=2048+2048 by decide,add,h.step.extra,h.extra,
    Bool.xor_assoc,lower s off,y,t,z,w]

/-- The input to the physical XOR is the freshly written record,
in either branch. Both original records are recovered at this time.
For the high command the destination is W, for the low command U. -/
theorem Config.accumulate (h : Config s x) (start : Start s) :
    frame x 4096 (output s)=(x (output s) ^^ frame x 2048 (target s)) := by
  rw [h.update.1,h.sites.1,output,chosen]
  cases p : s.g
  · simp only [Bool.false_eq_true,↓reduceIte]
    rw [(h.select p).2,h.values.2.1,h.values.2.2.1,h.values.2.2.2.1,start.1,start.2 p]
    simp
  simp only [↓reduceIte]
  rw [h.round.values.2.2.2.1,(fields s).2.2.2.1,h.values.2.2.2.1,p,start.1]
  simp

/-- The complete operation at *every* two-sweep boundary. The
selector is a local gate, and each of the two data bits is free. -/
theorem Config.repeat (h : Config s x) (start : Start s) (n : Nat) :
    let y := frame x (4096*n)
    let z := frame y 2048
    let w := frame y 4096
    frame y 15 (-25)=(!s.g) ∧
    z (target s)=(!y (target s)) ∧ z (neighbor s)=y (neighbor s) ∧
    frame z 15 (-29)=((!z (target s)) ^^ (s.g && z (neighbor s))) ∧
    w (output s)=(y (output s) ^^ z (target s)) ∧
    (∀ j≥ -29, w j=y j) := by
  induction n generalizing s x with
  | zero =>
    simp only [Nat.mul_zero,Ruler.origin]
    exact ⟨h.read.1,h.update.1,h.update.2,(h.use start.1).1,
      h.accumulate start,h.restore⟩
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm,add]
    exact ih (s:=again s) h.round start.closed

end Rule30.HeadRoute.Pair
