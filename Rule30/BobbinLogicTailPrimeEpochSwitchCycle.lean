import Rule30.BobbinLogicTailPrimeEpochSwitchBranch

/-!
A recurring nonlinear write and recovery of the work bit. Four
visits on a single orbit realize the four pairs (zero,marker).
In each case the work cell holds its original value at entry,
receives a NAND-controlled toggle, then a marker-controlled value.
The next bit receives a separate controlled toggle on that second tick.
No intervention, padding or restart is used between visits.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Switch

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

def initial (b : Bool) : State := ⟨true,(false,false),(true,true),false,b⟩

private def cycle (b : Bool) :=
  if b then 0xfd76c2b8d150333df7c0bcd94053 else 0x7c74c6b0c17073bcf5c4b4c96013

def model (b : Bool) (j : Nat) := read (cycle b >>> (7*(j%16))).testBit

/-- Index the four launch phases by the two generated controls. -/
def phase (hit marker : Bool) : Nat :=
  if hit then (if marker then 8 else 0) else (if marker then 4 else 12)

private theorem progression (b : Bool) (j : Nat) :
    model b (j+1)=next false (model b j) := by
  have e : ∀ (b : Bool) (i : Fin 16),
      model b (i.val+1)=next false (model b i.val) := by decide +kernel
  have h := e b ⟨j%16,by omega⟩
  simpa only [model,show (j%16+1)%16=(j+1)%16 by omega,Nat.mod_mod] using h

theorem repeats (b : Bool) (j k : Nat) : model b (j+16*k)=model b j := by
  rw [model,model,show (j+16*k)%16=j%16 by omega]

private theorem table (b hit marker : Bool) :
    let j := phase hit marker
    let u := model b j
    let v := model b (j+1)
    let w := model b (j+2)
    u.select=true ∧ u.left.1=false ∧ number v.right=(if hit then 0 else 2) ∧
    v.mark=marker ∧ w.work=b ∧ w.mark=(marker ^^ hit) ∧ w.right.2=(!hit) ∧
    w.left.2=(!hit) := by
  decide +revert +kernel

variable {s : Tape} {b : Bool}

theorem follows (h : read s=initial b) (j : Nat) : state false s j=model b j := by
  induction j with
  | zero => rw [state,start,h];cases b <;> decide
  | succ j ih => rw [command,ih,progression]

theorem higher_write (s : Tape) (j : Nat) :
    let v := state false s j
    data false s (time j+2) 7 =
      (visit false s j 7 ^^ ((v.mark == v.work) && (v.right.2 || v.left.2))) := by
  have e : ∀a b c d e : Bool,
      ((e ^^ (d || c)) ^^ ((d ^^ (c || b)) || (c ^^ (b || a)))) =
      (e ^^ ((c == d) && (b || a))) := by decide
  dsimp only [state,read,visit]
  rw [drift _ _ (_+1) 5,drift _ _ _ 5,drift _ _ _ 4,drift _ _ _ 3]
  exact e _ _ _ _ _

def Pulse (s : Tape) (b hit marker : Bool) (j : Nat) :=
  let v := state false s (j+1)
  let w := state false s (j+2)
  let t := time (j+2)
  operation s j ∧ number v.right=(if hit then 0 else 2) ∧ v.mark=marker ∧
    w.mark=(marker ^^ hit) ∧ data false s t 6=b ∧
    data false s (t+1) 6=(b ^^ (!(hit && marker))) ∧
    data false s (t+2) 6=(b ^^ marker) ∧
    data false s (t+2) 7=(data false s t 7 ^^ ((!hit) && (marker == b)))

theorem pulse (h : read s=initial b) (hit marker : Bool) (k : Nat) :
    Pulse s b hit marker (phase hit marker+16*k) := by
  let j := phase hit marker+16*k
  have shift (i : Nat) : state false s (j+i)=model b (phase hit marker+i) := by
    rw [follows h,show j+i=phase hit marker+i+16*k by unfold j;omega,repeats]
  have z := table b hit marker
  dsimp only at z
  rw [←shift 1,←shift 2,←show state false s j=model b (phase hit marker) by
    simpa only [Nat.add_zero] using shift 0] at z
  obtain ⟨p,q,r,m,a,c,d,g⟩ := z
  have e : operation s j := operate ⟨p,q⟩
  have w := a
  have l := c
  have f := d
  simp only [state,read,visit] at w l f
  refine ⟨e,r,m,c,w,?_,?_,?_⟩
  · rw [drift _ _ _ 4,w,l,f]
    exact (show ∀ b h m : Bool, (b ^^ ((m ^^ h) || !h))=(b ^^ (!(h && m)))
      by decide) _ _ _
  · have u := e.2.2
    rw [c,d] at u
    simp only [visit,w] at u
    rw [u]
    exact (show ∀ b h m : Bool, (b ^^ ((m ^^ h) == !h))=(b ^^ m) by decide) _ _ _
  have y := higher_write s (j+2)
  dsimp only [visit] at y
  rw [y,c,a,d,g]
  exact (show ∀ f h m b : Bool, (f ^^ (((m ^^ h) == b) && (!h || !h)))=
    (f ^^ ((!h) && (m == b))) by decide) _ _ _ _

/-- Matching marker and work leave ray six low. The very next tick
    therefore applies the newly written higher bit to ray eight. -/
theorem consume {hit marker : Bool} {j : Nat} (h : Pulse s b hit marker j) :
    let t := time (j+2)
    data false s (t+3) 8 =
      (data false s (t+2) 8 ^^ (if marker=b then data false s (t+2) 7 else true)) := by
  obtain ⟨_,_,_,_,_,_,w,_⟩ := h
  dsimp only
  rw [drift _ _ (_+2) 6,w]
  cases marker <;> cases b <;> simp

theorem use_complement {j : Nat} (h : Pulse s b false b j) :
    let t := time (j+2)
    data false s (t+3) 8 = (data false s (t+2) 8 ^^ !data false s t 7) := by
  have g := consume h
  obtain ⟨_,_,_,_,_,_,_,f⟩ := h
  dsimp only at g ⊢
  rw [g,if_pos rfl,f]
  simp

end Field.Pair.Prime.Epoch.Half.Memory.Switch
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
