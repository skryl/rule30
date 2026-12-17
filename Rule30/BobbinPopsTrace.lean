import Rule30.ForwardLoomBobbinPop

/-!
Record high commands at their actual FIFO cuts. A trace is only
valid while highs are really present. A tape of length L delays
the first emitted residue by exactly L high pops.
-/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Pops
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 600000

abbrev Stream := Nat → Digit
def steps (s : State) : Nat → State
  | 0 => s
  | k+1 => pop (steps s k)

def Streamed (s : State) (f : Stream) (h : Nat) :=
  ∀ j<h,(steps s j).ones.head?=some (f j)

def Period (f : Stream) (n : Nat) := ∀ i,f (i+n)=f i
def block (f : Stream) (k : Nat) : Tape := (List.range k).map f
def emitted (s : State) (f : Stream) (k : Nat) := send s.write (block f k)

variable {s : State} {f : Stream} {i j h k n : Nat}

theorem steps.add (s : State) (k n : Nat) :
    steps s (k+n)=steps (steps s k) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ,steps,ih,steps]

theorem Streamed.short (g : Streamed s f h) (l : k≤h) : Streamed s f k :=
  fun j d => g j (by omega)

theorem Streamed.later (g : Streamed s f h) (l : k+n≤h) :
    Streamed (steps s k) (fun j => f (k+j)) n := by
  intro j d
  rw [←steps.add]
  exact g _ (by omega)

theorem block.length (f : Stream) (k : Nat) : (block f k).length=k := by
  simp [block]

theorem block.tip (f : Stream) (k : Nat) : block f (k+1)=block f k++[f k] := by
  simp [block,List.range_succ]

theorem block.slice (f : Stream) (k n : Nat) :
    block f (k+n)=block f k++block (fun j => f (k+j)) n := by
  simp [block,List.range_add,Function.comp_def]

theorem block.get (f : Stream) (l : i<h) : (block f h)[i]?=some (f i) := by
  rw [block,List.getElem?_map,List.getElem?_range l]
  rfl

theorem Streamed.account (g : Streamed s f k) :
    (steps s k).write=(emitted s f k).write ∧
    block f k++(steps s k).ones=s.ones++(emitted s f k).ones := by
  induction k with
  | zero => simp [block,steps,emitted,send.nil]
  | succ k ih =>
    obtain ⟨a,b⟩ := ih (g.short (by omega))
    obtain ⟨xs,u⟩ := List.head?_eq_some_iff.mp (g k (by omega))
    have d : steps s (k+1)=⟨next (steps s k).write (f k),xs++put (steps s k).write (f k)⟩ := by
      rw [steps,pop,u]
    rw [u] at b
    have w : emitted s f (k+1)=
        ⟨next (emitted s f k).write (f k),
          (emitted s f k).ones++put (emitted s f k).write (f k)⟩ := by
      rw [emitted,block.tip,send.append,send.cons,send.nil]
      simp [pre,emitted]
    rw [d,w,block.tip,a]
    refine ⟨rfl,?_⟩
    simpa [List.append_assoc] using congrArg (fun v => v++put (emitted s f k).write (f k)) b

theorem Streamed.width (g : Streamed s f k) :
    k+(steps s k).ones.length=s.ones.length+(emitted s f k).ones.length := by
  have d := congrArg List.length g.account.2
  rwa [List.length_append,List.length_append,block.length] at d

theorem Streamed.child (g : Streamed s f k) (l : s.ones.length+i<k) :
    (emitted s f k).ones[i]?=some (f (s.ones.length+i)) := by
  have d := congrArg (fun w : Tape => w[s.ones.length+i]?) g.account.2.symm
  dsimp only at d
  rwa [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
       List.getElem?_append_left (by rw [block.length];omega),block.get f l] at d

theorem Streamed.initial (g : Streamed s f s.ones.length) : s.ones=block f s.ones.length :=
  (List.append_inj_left g.account.2 (block.length _ _)).symm

end Rule30.ForwardLoom.Bobbin.Fifo.Pops
