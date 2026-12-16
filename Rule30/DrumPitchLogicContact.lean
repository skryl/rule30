import Rule30.DrumPitchLogicOrbit

/-! A causal test on the actual split lamp. Delete the high in any repeated
live group. The rest of the slot then applies the original compiled map to
the pair with just its front bit cleared. All later commands are preserved.
The intervention is separate from the ordinary run in Logic.runSlot. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic
open Packet
open Recurrent (frame toggle)
open DrumMirror.Rail (Held check)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

namespace Contact

/-- The rear bit selects the Pitch column. These two cuts use different
physical commands and have different continuations. -/
def left (r : Bool) : Ops := if r then [10,11] else [10,11,17,8]
def right (r : Bool) : Ops := if r then [8,16] else []
def point (r : Bool) : Extra := if r then 15 else 8
def before (r : Bool) : Label := if r then 0 else 3
def after (r : Bool) : Label := if r then 4 else 2
def altered (i : Extra) := evolve (EdgeTrain.edit (late i) 19 false) 1
def path (r : Bool) : DrumMirror.Rail.Bounds := [(21,if r then "33133" else "33313")]

theorem cuts : ∀r,
    codes live=codes (left r)++(seq (point r)++codes (right r)) ∧
    (left r).length=Penta.Pitch.column r ∧ (right r).length=4-Penta.Pitch.column r ∧
    word (before r)=(spec (point r)).input ∧
    beamVal (point r)=true ∧ (spec (point r)).m=23 ∧
    check 20 (word (after r)) [153202] (path r) 21 (altered (point r))=true :=
  by decide +kernel

theorem ends : ∀u, front u=true →
    verify u (before (rear u)) 0 (left (rear u)) (fullState u)=true ∧
    verify (invert u) (fullState (invert u)) (Penta.Pitch.column (rear u)+1)
      (right (rear u)) (after (rear u))=true := by decide +kernel

variable {x : Row} {ys : List Nat} {u : Data} {r : Bool}

/-- The changed lamp still leaves 21 known cells after the next tick.
The last command of the triple restores the full packet interface. -/
theorem turnOff (h : Held x (seq (point r)++ys) 20 (spec (point r)).input) :
    read (film x)=true ∧ Held (fire (film x)) ys 20 (word (after r)) := by
  obtain ⟨_,_,_,_,b,m,c⟩ := cuts r
  have e := (contacts h).2.trans b
  refine ⟨e,?_⟩
  have eq : toggle (run (film x) 8) (-1)=EdgeTrain.put (run (film x) 8) (-1) false := by
    funext j
    rw [toggle,EdgeTrain.put]
    split
    · subst j
      exact congrArg Bool.not e
    rfl
  have t : Has (toggle (run (film x) 8) (-1)) (-20) 23 (EdgeTrain.edit (late (point r)) 19 false) := by
    rw [eq,←m]
    exact DrumMirror.replace (long h) 19 false
  have a := t.after (m:=21) 1 (by decide)
  have z : Held (tick (film x)) ([153202]++ys) 21 (altered (point r)) := by
    refine ⟨protectedTape (halfBlock h).2,?_⟩
    intro i l
    rw [altered,a _ l,tick,DrumMirror.Rail.shift]
    congr 1
    omega
  have d := z.pass (by rw [List.all_cons,Carry.single];rfl) c
  rw [show [153202].length=1 by rfl,remaining] at d
  exact d

theorem group (h : Held x (codes live++ys) 20 (word (fullState u))) (b : front u=true) :
    let k := Penta.Pitch.column (rear u)
    Penta.Tern.lamp (film x) k=true ∧
      Held (stepBy (fire (Penta.Tern.frame (film x) k)) (4-k)) ys 20 (word (fullState (invert u))) := by
  obtain ⟨a,l,d,e,_⟩ := cuts (rear u)
  rw [a,List.append_assoc,List.append_assoc] at h
  have p := (execute h ((ends u b).1)).1
  rw [e,l] at p
  obtain ⟨high,t⟩ := turnOff p
  have z := (execute t ((ends u b).2)).1
  rw [place,atLamp] at high
  rw [place,d] at z
  exact ⟨high,z⟩

theorem split (p : Ops) (a b : Nat) :
    loop p (a+b)=loop p a++loop p b := by
  induction a with
  | zero => simp [loop]
  | succ a ih => rw [Nat.succ_add,loop,loop,ih,List.append_assoc]

/-- Repeated live groups start with j=1. Group zero contains the opening
commands and is deliberately outside the deletion claim. -/
def source (j : Nat) (u : Data) := 5*j+Penta.Pitch.column (rear u)

variable {R j : Nat} {f : Update}

theorem restore (h : 2≤R) (a : Ready x ys R f u) (b : front u=true)
    (lo : 1≤j) (hi : j<3*R) :
    let k := source j u
    Penta.Tern.lamp x k=true ∧
      Held (stepBy (fire (Penta.Tern.frame x k)) (20*R-(k+1))) ys 20 (entry (f (invert u))) := by
  have z := Door.release a
  rw [body,lights,show 3*R-1=(j-1)+((3*R-j-1)+1) by omega,split,loop,
    ←(packet u).2] at z
  simp only [append,List.append_assoc] at z
  have head := (execute z (gates u).2.1).1
  have pre := (execute head (repeatCheck (gates u).2.2.1 rfl (j-1))).1
  rw [loopLength (p:=live) rfl,show opening.length=4 by rfl,←stepBy_add] at pre
  obtain ⟨high,g⟩ := group pre b
  have post := (execute g (repeatCheck (gates (invert u)).2.2.1 rfl (3*R-j-1))).1
  have endSlot := (execute post (close R f (invert u))).1
  rw [←atLamp,←place,←stepBy_add,aligned,show 1+(4+5*(j-1)+Penta.Pitch.column (rear u))=source j u
    by unfold source;omega,atLamp] at high
  rw [loopLength (p:=live) rfl,(durations h f).2,(packet _).1,←stepBy_add,←stepBy_add,
    ←place,←stepBy_add,aligned,show 1+(4+5*(j-1)+Penta.Pitch.column (rear u))=source j u
      by unfold source;omega,
    show 4-Penta.Pitch.column (rear u)+(5*(3*R-j-1)+5*R)=20*R-(source j u+1) by
      unfold source Penta.Pitch.column;split <;> omega] at endSlot
  exact ⟨high,endSlot⟩

/-- Use absolute times from the installed row. The true lamp is cleared
after sampling. At the next slot the intervention has changed the input
to the compiled update, with the complete future program preserved. -/
theorem reaction (p : Program) (h : 2≤R) (u : Data) (tail : Row) (s : Nat)
    (b : front (state p u s)=true) (lo : 1≤j) (hi : j<3*R) :
    let x := row p R u tail
    let v := state p u s
    let k := 20*R*s+source j v
    let z := stepBy (fire (Penta.Tern.frame x k)) (20*R-(source j v+1))
    Penta.Tern.lamp x k=true ∧ Stored p R (s+1) z (p s (invert v)) ∧
      delivered x k (20*R*(s+1))=front (p s (invert v)) := by
  dsimp only
  have a := epoch p h u tail s
  have lit := (restore h (a 0) b lo hi).1
  refine ⟨?_,?_,?_⟩
  · rw [←atLamp,compose,atLamp]
    exact lit
  · intro m
    rw [compose]
    exact (restore h (a m) b lo hi).2
  have w := (restore h (a 1) b lo hi).2
  rw [←compose] at w
  have t := (Door.pins (Logic.enter (f:=p (s+1)) (ys:=[]) w).1).1
  let d := source j (state p u s)
  have l : d+1≤20*R := by unfold d source Penta.Pitch.column;split <;> omega
  rw [Socket.afterVeto,
    show 20*R*s+d+1+(20*R-(d+1))=20*R*(s+1) by rw [Nat.mul_succ];omega,
    show 31+39*(20*R-(d+1))=39*(20*R*(s+1))-(39*(20*R*s+d)+8) by
      rw [Nat.mul_succ];omega] at t
  exact t

/-- On input 11 the ordinary NAND pin is low. Removing just one actual
block-2 high gives a high pin with the other lane still high. -/
theorem nandTest (h : 2≤R) (u : Data) (tail : Row) (s : Nat)
    (b : state (fun _ => nandWrite) u s=3) (lo : 1≤j) (hi : j<3*R) :
    let x := row (fun _ => nandWrite) R u tail
    let k := 20*R*s+(5*j+2)
    let d := 20*R*(s+1)
    Penta.Tern.lamp x k=true ∧ Penta.Tern.pin x d=false ∧ delivered x k d=true ∧
      Stored (fun _ => nandWrite) R (s+1)
        (stepBy (fire (Penta.Tern.frame x k)) (20*R-(5*j+2+1))) 3 := by
  have v := reaction (fun _ => nandWrite) h u tail s (by rw [b];rfl) lo hi
  have a := (observe (fun _ => nandWrite) h u tail (s+1)).1
  dsimp only at v ⊢
  rw [b,show source j 3=5*j+2 by rfl] at v
  rw [state,b] at a
  exact ⟨v.1,a,v.2.2,v.2.1⟩

end Contact
end Rule30.DrumPitch.Carry.Duplex.Socket.Logic
