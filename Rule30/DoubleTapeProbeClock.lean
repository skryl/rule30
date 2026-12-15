import Rule30.DoubleTapeProbe

/-! One constant card on the lower tape powers every return.
At each available visit a single cell of a common 13-cell patch
chooses between the two next states. The edited and unedited
evolutions both continue to obey the feedback law forever. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe
open Routing.Op Ruler Receiver.Wave.Dispatch
set_option Elab.async false

def build : Nat → Row
  | 0 => fun _ => false
  | n+1 => make (build n)
def tape : Row := fun i => build (-i).toNat i
def Here (x : Row) (q : Bool) := Down x tape ∧ Mode x (state q)
def bitAt (x : Row) (i : Nat) := run x (404*i) 7
def senseAt (x : Row) (i : Nat) := sense (run x (404*i))

variable {x y : Row} {i k m n : Nat} {p q b : Bool}

theorem built (hn : k≤n) (hm : k≤m) : Pins (build n) k (build m) := by
  induction k generalizing n m with
  | zero => intro j lo hi;omega
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases m with
      | zero => omega
      | succ m =>
        rw [build,build]
        exact fun j lo hi => make.pins (ih (by omega : k≤n) (by omega : k≤m)) j (by omega) hi

theorem tape.pins (n : Nat) : Pins tape n (build n) :=
  fun i lo hi => built (Nat.le_refl (-i).toNat) (by omega) i (by omega) hi

theorem tape.supply : LeftEq tape (make tape) := by
  intro j hi
  let n := (-j).toNat
  have e := tape.pins (n+1) j (by unfold n;omega) hi
  rw [build] at e
  exact e.trans (make.pins (tape.pins n) j (by unfold n;omega) hi).symm

theorem output (h : Mode x (state q)) : x 7=q := by
  have z : 9<width (state q) := by cases q <;> decide
  exact (h.now 9 z).trans (by cases q <;> decide)

theorem Here.drive (h : Here x q) : Drive x := Probe.drive (LeftEq.trans h.1 tape.supply)
theorem Here.read (h : Here x q) : x 7=q := output h.2

theorem Here.next (h : Here x q) : Here (run x 404) (sample x) :=
  send (LeftEq.trans h.1 tape.supply) h.2

theorem Here.advance (h : Here x q) (i : Nat) : Here (run x (404*i)) (bitAt x i) := by
  induction i with
  | zero => rw [bitAt,Nat.mul_zero,run,h.read];exact h
  | succ i ih => rw [bitAt,Nat.mul_succ,run_add,ih.next.read];exact ih.next

theorem Here.recur (h : Here x q) (i : Nat) :
    bitAt x (i+1)=run x (404*i+11) 11 ∧
      bitAt x (i+1)=(!bitAt x i && senseAt x i) := by
  have a := h.advance i
  have b : bitAt x (i+1)=sample (run x (404*i)) := by
    rw [bitAt,Nat.mul_succ,run_add,a.next.read]
  rw [b,run_add]
  exact ⟨rfl,branch a.2⟩

theorem Here.opening (h : Here x q) (i : Nat) :
    ∃ j, i≤j ∧ j≤i+1 ∧ Here (run x (404*j)) false := by
  cases e : bitAt x i
  · exact ⟨i,by omega,by omega,e ▸ h.advance i⟩
  have z := (h.recur i).2
  rw [e,Bool.not_true,Bool.false_and] at z
  exact ⟨i+1,by omega,by omega,z ▸ h.advance (i+1)⟩

theorem Here.periodic (h : Here x q) : Pulse.eventuallyRepeats x := by
  apply Pulse.half_period 404 0 404 (-406) (by decide)
  intro j hi
  have u := h.next.1 (j+406) (by omega)
  have v := h.1 (j+406) (by omega)
  rw [shift,show j+406+ -2=j+↑(404:Nat) by omega] at u v
  rw [frame,Ruler.origin,u,v]

/-- When the trit holds 1, both settings preserve all trit sites.
At 10 the patch chooses one bit. Its next twelve sites are blank. -/
def patch (x : Row) (p : Bool) : Row := fun i =>
  if 10≤i ∧ i≤22 then decide (i=10) && p else x i

def word (p : Bool) := 3415+4096*p.toNat
def input (p : Bool) : Row := fun i =>
  if i< -2 then tape (i+2) else (word p).testBit (i+2).toNat

theorem patch.single (x : Row) (j : Int) : patch x false j≠patch x true j ↔ j=10 := by
  by_cases e : j=10
  · subst j;simp [patch]
  simp [patch,e]

theorem patch.outside (x : Row) (p : Bool) (j : Int) (h : j<10 ∨ 22<j) :
    patch x p j=x j := if_neg (by omega)

theorem chosen (v : Fits x (-2) 25 (word p)) : Mode x 1 ∧ sample x=p := by
  have data (b : Bool) : LowEq (word b) 3415 12 ∧
      LowEq (evolve (word b) 9) 8 4 ∧ (evolve (word b) 11).testBit 2=b := by
    decide +revert +kernel
  obtain ⟨a,c,e⟩ := data p
  refine ⟨⟨fun i hi => (v i (by change i<12 at hi;omega)).trans (a.read i hi),?_⟩,?_⟩
  · intro i hi
    have lt : i<4 := hi
    exact (Receiver.Wave.Dispatch.read v 9 i (by omega)).trans (c.read i lt)
  exact (Receiver.Wave.Dispatch.read v 11 2 (by decide)).trans e

theorem set (a : Mode x 1) (p : Bool) : Mode (patch x p) 1 ∧ sample (patch x p)=p := by
  apply chosen
  intro i hi
  rw [patch]
  split
  · have v (b : Bool) (j : Fin 25) : 12≤j.val →
        (decide (-2+(j.val:Int)=10) && b)=(word b).testBit j.val := by
      decide +revert +kernel
    exact v p ⟨i,hi⟩ (by dsimp;omega)
  have z : i<12 := by omega
  rw [a.now _ z]
  exact ((show ∀ b : Bool, LowEq 3415 (word b) 12 by decide) p).read i z

theorem choose (l : Down x (make y)) (a : Mode x 1) (p : Bool) :
    Down (run (patch x p) 404) y ∧ Mode (run (patch x p) 404) (state p) := by
  have c : Down (patch x p) (make y) := by
    intro j hi
    rw [shift,patch.outside _ _ _ (by omega)]
    exact l _ hi
  have r := send (q:=false) c (set a p).1
  rwa [(set a p).2] at r

theorem Here.force (h : Here x false) (p : Bool) :
    Here (patch x p) false ∧ Here (run (patch x p) 404) p := by
  refine ⟨⟨?_,(set h.2 p).1⟩,choose (LeftEq.trans h.1 tape.supply) h.2 p⟩
  intro j hi
  rw [shift,patch.outside _ _ _ (by omega)]
  exact h.1 _ hi

theorem input.ready (p : Bool) : Here (input p) false ∧ sample (input p)=p := by
  have v : Fits (input p) (-2) 25 (word p) := by
    intro j hi
    rw [input,if_neg (by omega),show (-2+(j:Int)+2).toNat=j by omega]
  refine ⟨⟨?_,(chosen v).1⟩,(chosen v).2⟩
  intro i hi
  rw [shift,input,if_pos (by omega),show i+ -2+2=i by omega]

theorem input.single (j : Int) : input false j≠input true j ↔ j=10 := by
  by_cases lo : j< -2
  · simp [input,lo,show j≠10 by omega]
  by_cases hi : 10<j
  · have h (p : Bool) : input p j=false := by
      rw [input,if_neg lo]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
        (by cases p <;> decide : word p<2^13)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [h,show j≠10 by omega]
  have a (i : Fin 13) :
      (word false).testBit i.val≠(word true).testBit i.val ↔ i.val=12 :=
    by decide +revert +kernel
  rw [input,input,if_neg lo,if_neg lo,a ⟨(j+2).toNat,by omega⟩]
  dsimp;omega

theorem input.blank (p : Bool) (j : Int) (hi : 10<j) : input p j=false := by
  rw [input,if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    (by cases p <;> decide : word p<2^13)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem input.decision (p : Bool) : bitAt (input p) 1=p := by
  rw [show 1=0+1 by decide,((input.ready p).1.recur 0).1]
  exact (input.ready p).2

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe
