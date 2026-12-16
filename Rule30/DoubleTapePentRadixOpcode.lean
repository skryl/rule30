import Rule30.DoubleTapePentRadixSevenSix

/-! The first input to a new scan is a bit of a freshly generated
19-bit Holly command. One 20-bit preparation supplies the high bit.
The 18 lower bits and the complete remaining tape are fixed. Both
possible full commands protect that same continuation. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Opcode
open Fir (view)
open Routing.Op (LeftEq readied ready recover)
open Hub (replace)

def writer : Routing.Op := ⟨13,20,91016,12⟩
def key (b : Bool) := if b then 366651 else 104507
def body (y : Row) := view ((command (key false)).load y) (-1)
def base (y : Row) := writer.load (body y)
def edge (x : Row) := view (run x 13) (-6)
def pulse (x : Row) := edge x (-1)

set_option maxRecDepth 12000
set_option maxHeartbeats 120000000

theorem writer_safe : writer.Safe := by
  refine ⟨by decide,by decide,?_⟩
  decide +kernel

theorem key_safe (b : Bool) : guard (key b)=true := by decide +revert +kernel

variable {x y : Row}

theorem base_same {j : Int} (l : j<0)
    (h : ∀k,j+38≤k → k<0 → x k=y k) : base x j=base y j := by
  apply Twig.opSame writer_safe l
  intro k p u
  change j+↑(20:Nat)≤k at p
  rw [body,body,view,view]
  apply Twig.opSame (shielded (key_safe false)) (by omega)
  intro i a b
  change -1+k+↑(19:Nat)≤i at a
  exact h i (by omega) b

open Rule30.Packet (Has evolve)

private def sample (b : Bool) (y : Row) : Row := fun j =>
  if j<0 then replace ((command (key false)).load y) (-1) b j else false

private theorem low (b : Bool) : (command (key b)).Present (sample b y) := by
  have h := (ready (shielded (key_safe false)) y).1
  intro k l
  change k<19 at l
  change (key b).testBit k=sample b y (-↑(19:Nat)+↑k)
  rw [sample,if_pos (by omega),replace]
  by_cases a : k=18
  · subst k
    cases b <;> rfl
  rw [if_neg (by omega)]
  have z : Nat.testBit 104507 k=((command (key false)).load y) (-↑(19:Nat)+↑k) := h k l
  rw [←z]
  exact (by decide : ∀v : Bool,∀r : Fin 18,(key v).testBit r.val=Nat.testBit 104507 r.val)
    b ⟨k,by omega⟩

private theorem level (b : Bool) (t : Nat) (l : t≤12) (k : Fin 2) :
    run (sample b y) t (-19+↑t+↑k.val)=
      (evolve (Plan.Packed.join 1 19 (key b) 0) t).testBit k.val := by
  have h : Has (sample b y) (-19) 19 (key b) := low b
  have a : Has (sample b y) 0 7 0 := by
    intro j _
    simp [sample]
    omega
  exact ((h.append a).after (m:=2) t (by omega) k.val k.isLt).symm

private theorem same12 (b : Bool) (t : Nat) (l : t≤12) (j : Int) (r : j< -19+↑t) :
    run (sample b y) t j=run (sample false y) t j := by
  induction t generalizing j with
  | zero =>
    change sample b y j=sample false y j
    simp [sample,replace,show j≠ -1 by omega]
  | succ t ih =>
    have eq (a : Int) (u : a< -19+↑t+2) :
        run (sample b y) t a=run (sample false y) t a := by
      by_cases w : a< -19+↑t
      · exact ih (by omega) _ w
      let k : Fin 2 := ⟨(a+19-↑t).toNat,by omega⟩
      have e : a= -19+↑t+↑k.val := by unfold k;dsimp;omega
      rw [e,level b t (by omega),level false t (by omega)]
      exact (by decide : ∀v : Bool, ∀s : Fin 12, ∀k : Fin 2,
        (evolve (Plan.Packed.join 1 19 (key v) 0) s.val).testBit k.val=
        (evolve (Plan.Packed.join 1 19 (key false) 0) s.val).testBit k.val)
        b ⟨t,by omega⟩ k
    rw [run,run,step,step,eq _ (by omega),eq _ (by omega),eq _ (by omega)]

private theorem last (b : Bool) (y : Row) : run (sample b y) 12 (-7)=true := by
  have h := level (y:=y) b 12 (by decide) 0
  cases b <;> exact h

private theorem stable (b : Bool) (j : Int) (l : j< -6) :
    run (sample b y) 13 j=run (sample false y) 13 j := by
  have e (a : Int) (u : a≤ -7) : run (sample b y) 12 a=run (sample false y) 12 a := by
    by_cases q : a= -7
    · rw [q,last,last]
    exact same12 b 12 (by decide) a (by omega)
  change step (run (sample b y) 12) j=step (run (sample false y) 12) j
  rw [step,step,e _ (by omega),e _ (by omega)]
  by_cases q : j= -7
  · rw [q,last]
    simp [localRule]
  rw [e _ (by omega)]

private theorem zero (y : Row) : LeftEq (sample false y) ((command (key false)).load y) := by
  intro j l
  have h := (ready (shielded (key_safe false)) y).1 18 (by decide)
  rw [sample,if_pos l,replace]
  split
  · rename_i h'
    rw [h']
    exact h
  rfl

private theorem same (b : Bool) :
    LeftEq (sample b y) ((command (key b)).load y) := by
  have s := shielded (key_safe b)
  obtain ⟨p,h⟩ := ready s y
  have w := (readied (shielded (key_safe false)) (zero y)).2
  intro j l
  apply recover (n:=(-j).toNat) s (low b) p _ j (by omega) l
  intro k _ u
  rw [h _ u,←w _ u]
  change run _ 13 (k+13-19)=run _ 13 (k+13-19)
  exact stable b _ (by omega)

theorem restored (g : LeftEq x (base y)) (b : Bool) :
    LeftEq (replace (edge x) (-1) b) ((command (key b)).load y) := by
  suffices LeftEq (replace (edge x) (-1) b) (sample b y) from this.trans (same b)
  have h := (readied writer_safe (y:=body y) g).2
  intro j l
  rw [sample,if_pos l,replace,replace]
  split
  · rfl
  rename_i r
  have e := h (j+1) (by omega)
  change run x 13 (j+1+13-20)=((command (key false)).load y) (-1+(j+1)) at e
  rw [edge,view,←show j+1+13-20= -6+j by omega,e,show -1+(j+1)=j by omega]

theorem natural (x : Row) : replace (edge x) (-1) (pulse x)=edge x := by
  funext j
  rw [replace,pulse]
  split
  · rename_i h
    rw [h]
  rfl

theorem issued (g : LeftEq x (base y)) :
    LeftEq (edge x) ((command (key (pulse x))).load y) := by
  have h := restored g (pulse x)
  rwa [natural] at h

end Rule30.HiddenTile.Holly.Home.Radix.Opcode
