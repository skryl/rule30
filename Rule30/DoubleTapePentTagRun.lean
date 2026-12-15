import Rule30.DoubleTapePentTagSource
import Rule30.DoubleTapePentSelect
import Rule30.DoubleRelayWatchBeatLate

/-!
A common finite block of cyclic Pent commands. Each transfer returns
to the same sites. The next command consumes the actual physical label.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Tag
open Rule30.Two.Feedback.Five.Watch
set_option Elab.async false

def ticks (n : Nat) := 6566*n

def load (i : Nat) : Nat → Row → Row
  | 0,y => y
  | n+1,y => (table (action (phase i))).make (load (i+1) n y)

def init (n : Nat) (y : Row) (q : State) : Row := fun j =>
  if j< -2 then load 0 n y (j+2) else select (seed 4) q j

def Stored (q : State) (i n : Nat) (y x : Row) : Prop :=
  Down x (load i n y) ∧ Mode x (labelAt q i)

variable {x y : Row} {i n k : Nat} {q : State}

theorem prepare (q : State) (n : Nat) (y : Row) : Stored q 0 n y (init n y q) := by
  constructor
  · intro j hj
    rw [shift,init,if_pos (by omega),show j+(-2)+2=j by omega]
  · exact ((seed_ready 4).select q).copy (fun j hj => if_neg (by omega))

theorem right (n : Nat) (y : Row) (q : State) (j : Int) (l : 44≤j) :
    init n y q j=false := by rw [init,if_neg (by omega),blank _ _ l]

theorem single (n : Nat) (y : Row) (j : Int) :
    init n y 0 j≠init n y 4 j ↔ j= -2 := by
  by_cases e : j< -2
  · simp [init,e,show j≠ -2 by omega]
  rw [init,init,if_neg e,if_neg e,Pent.single]

theorem Stored.next (h : Stored q i (n+1) y x) :
    Stored q (i+1) n y (run x 6566) := by
  obtain ⟨l,m⟩ := h
  rw [load] at l
  exact transfer l m

theorem Stored.many (h : Stored q i (k+n) y x) :
    Stored q (i+k) n y (run x (ticks k)) := by
  induction k generalizing i x with
  | zero => rw [Nat.zero_add] at h;exact h
  | succ k ih =>
    rw [show k+1+n=k+n+1 by omega] at h
    rw [show i+(k+1)=i+1+k by omega,show ticks (k+1)=6566+ticks k by unfold ticks;omega,run_add]
    exact ih h.next

theorem progress (q : State) (k n : Nat) (y : Row) :
    Stored q k n y (run (init (k+n) y q) (ticks k)) := by
  simpa only [Nat.zero_add] using (prepare q (k+n) y).many (k:=k) (n:=n)

theorem tracked (q : State) (y : Row) (l : i≤n) :
    let x := run (init n y q) (ticks i)
    read x=labelAt q i ∧ word (phase i) (read x)=(source q i).tape := by
  have h := progress q i (n-i) y
  rw [Nat.add_sub_of_le l] at h
  dsimp only
  exact ⟨h.2.readout,by rw [h.2.readout,(faithful ..).1]⟩

theorem bit (h : Mode x q) : x (-2)=decide (q≠0) ∧ x (-1)=true := by
  have g : ∀ s : State, 1<width s ∧ (raw s).testBit 0=decide (s≠0) ∧
      (raw s).testBit 1=true := by decide +kernel
  have u := (g q).1
  exact ⟨(h.now 0 (by omega)).trans (g q).2.1,(h.now 1 u).trans (g q).2.2⟩

/-- The physical read pin changes from 0 to 1 when the only available
    input for the next command is the just-appended singleton. -/
theorem written (k n : Nat) (y : Row) (l : 4*k+2≤n) :
    let x := init n y 0
    run x (ticks (4*k+1)) (-2)=false ∧ run x (ticks (4*k+2)) (-2)=true ∧
    Mode (run x (ticks (4*k+2))) 4 := by
  have a := (progress 0 (4*k+1) (n-(4*k+1)) y).2
  have b := (progress 0 (4*k+2) (n-(4*k+2)) y).2
  rw [Nat.add_sub_of_le (by omega : 4*k+1≤n),labelAt,live,
      show phase (4*k)=0 by apply Fin.ext;dsimp [phase];omega] at a
  rw [Nat.add_sub_of_le l,labelAt,labelAt,live,
      show phase (4*k)=0 by apply Fin.ext;dsimp [phase];omega,
      show phase (4*k+1)=1 by apply Fin.ext;dsimp [phase];omega] at b
  exact ⟨(bit a).1,(bit b).1,b⟩

theorem low (h : Mode x 4) : Mode (Recurrent.toggle x (-2)) 0 := by
  obtain ⟨a,b⟩ := bit h
  constructor
  · intro j l
    change j<2 at l
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
    · change (!x (-2))=false
      rw [a];rfl
    exact b
  intro j p u
  change j≤0 at u
  omega

theorem dead (n : Nat) : labelAt 3 n=3 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [labelAt,ih]
    exact (show ∀ i : Fin 4, action i 3=3 by decide) _

/-- A single physical edit changes the generated singleton 1 into 0.
    The same third command consumes it, producing the empty word. -/
theorem drain (k n : Nat) (y : Row) :
    let x := run (init (4*k+2+(n+1)) y 0) (ticks (4*k+2))
    let z := Recurrent.toggle x (-2)
    Mode z 0 ∧ word (phase (4*k+2)) (read z)=[false] ∧
    Stored 3 (4*k+3) n y (run z 6566) := by
  let x := run (init (4*k+2+(n+1)) y 0) (ticks (4*k+2))
  let z := Recurrent.toggle x (-2)
  have p : Mode z 0 := low (written k _ y (Nat.le_add_right _ (n+1))).2.2
  have a : Down z (load (4*k+2) (n+1) y) := by
    intro j hj
    unfold z
    rw [shift,Recurrent.toggle,if_neg (by omega)]
    exact (progress 0 (4*k+2) (n+1) y).1 j hj
  have e : phase (4*k+2)=2 := by apply Fin.ext;dsimp [phase];omega
  rw [load] at a
  obtain ⟨b,c⟩ := transfer a p
  rw [e] at c
  dsimp only
  refine ⟨p,?_,b,?_⟩
  · rw [e,p.readout];rfl
  rw [dead]
  exact c

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Tag
