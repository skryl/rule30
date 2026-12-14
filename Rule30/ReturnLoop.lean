import Rule30.MotionDriver

/-!
A fixed cyclic program sends the physical bit out and back indefinitely.
An initial 20-tick turn loads a single raw bit into the return register.
Every instruction, including all its moving samples, recurs in one
autonomous Rule 30 orbit with ultimately periodic backgrounds.
-/
namespace Rule30.Reflect
open Motion ReturnMemory MotionDriver
open FiniteDriver (Machine joint)

def wire (u : List Cmd) := (build u).source

theorem fixed (u : List Cmd) : program (wire u) u=wire u := by
  cases u with
  | nil => rfl
  | cons c u =>
    rw [←build_ok]
    exact (build (c::u)).fixed (delayed c u)

variable {x : Row} {j : Int} {b : Bool} {u : List Cmd}

theorem Live.restart (h : Live x j b (wire u)) :
    Live (run x (Reflect.duration u)) j (answer u b) (wire u) := by
  exact Live.execute (u:=u) (y:=wire u) (by rw [fixed];exact h)

def cycle (u : List Cmd) (b : Bool) : Nat → Bool
  | 0 => b
  | n+1 => answer u (cycle u b n)

theorem Live.loop (h : Live x j b (wire u)) (n : Nat) :
    Live (run x (n*Reflect.duration u)) j (cycle u b n) (wire u) := by
  induction n with
  | zero => simpa [cycle,run] using h
  | succ n ih => rw [Nat.succ_mul,run_add,cycle];exact ih.restart

def seed (u : List Cmd) (b : Bool) : Row := fun i =>
  if i≤8 then reverseAt (wire u) (8-i).toNat
  else if i≤21 then RightMemory.payload (!b) (i-8) else false

theorem prepared (u : List Cmd) (b : Bool) :
    Live (run (seed u b) 20) 0 b (wire u) := by
  have p : Left (seed u b) 8 (reverseAt (wire u)) := by
    intro i
    rw [seed,if_pos (by omega : 8-(i:Int)≤8)]
    congr 1
    omega
  have q : Out (seed u b) 8 (!b) := by
    apply ReturnMemory.start
    intro i lo hi
    rw [seed,if_neg (by omega : ¬(8:Int)+i≤8),if_pos (by omega : (8:Int)+i≤21),
      show (8:Int)+i-8=i by omega]
  have v := q.bend p
  rw [Int.sub_self,Bool.not_not] at v
  exact ⟨v.1,v.2⟩

theorem input (u : List Cmd) (b : Bool) : seed u b 11=b := by
  cases b <;> rfl

theorem independent (u : List Cmd) (i : Int) (hi : i≠11) : seed u true i=seed u false i := by
  simp only [seed]
  split
  · rfl
  split
  · have e := RightMemory.one_cell (i-8) (by omega)
    rw [RightMemory.seed,RightMemory.seed,if_neg (by omega : ¬i-8≤0),
      if_neg (by omega : ¬i-8≤0)] at e
    exact e.symm
  rfl

theorem forever (u : List Cmd) (b : Bool) (n : Nat) :
    Live (run (seed u b) (20+n*Reflect.duration u)) 0 (cycle u b n) (wire u) := by
  rw [run_add]
  exact (prepared _ _).loop n

def clock (u v : List Cmd) (n : Nat) :=
  20+n*Reflect.duration (u++v)+Reflect.duration u

theorem boundary (u v : List Cmd) (b : Bool) (n : Nat) :
    Live (run (seed (u++v) b) (clock u v n)) 0 (answer u (cycle (u++v) b n))
      (program (wire (u++v)) v) := by
  have h := forever (u++v) b n
  rw [clock,run_add]
  apply at_boundary
  rw [fixed]
  exact h

theorem checkpoint (u v : List Cmd) (b : Bool) (n : Nat) :
    run (seed (u++v) b) (clock u v n) 1=answer u (cycle (u++v) b n) :=
  (boundary u v b n).read

theorem outbound (u v : List Cmd) (c : Cmd) (b : Bool) (n i : Nat) (hi : i<c.outward) :
    let t := clock u (c::v) n
    run (seed (u++c::v) b) (t+(c.gate.script.length+(10*i+2))) (-7+i+1) =
      c.gate.send (answer u (cycle (u++c::v) b n)) := by
  dsimp only
  rw [run_add]
  exact (boundary u (c::v) b n).right i hi

theorem inbound (u v : List Cmd) (c : Cmd) (b : Bool) (n i : Nat) (hi : i≤c.radius) :
    let t := clock u (c::v) n
    run (seed (u++c::v) b) (t+(c.clock+10*i)) (6*(c.radius:Int)-6*(i:Int)+1) =
      c.act (answer u (cycle (u++c::v) b n)) := by
  dsimp only
  rw [run_add]
  simpa only [Int.zero_add] using (boundary u (c::v) b n).back i hi

/-- The actual bits at the command boundary determine the next bit. -/
theorem physical_nand (u v : List Cmd) (a b : Bool) (n r : Nat) :
    let c : Cmd := ⟨Gate.test a,r⟩
    let z := run (seed (u++c::v) b) (clock u (c::v) n)
    z (-3)=a ∧ run z (177+70*r) 1=(!(z (-3) && z 1)) := by
  let c : Cmd := ⟨Gate.test a,r⟩
  have h := boundary u (c::v) b n
  have e := trigger (a:=a) h.left
  dsimp only
  refine ⟨e,?_⟩
  change run (run (seed (u++c::v) b) (clock u (c::v) n)) (177+70*r) (0+1) =
    (!(run (seed (u++c::v) b) (clock u (c::v) n) (0-3) &&
       run (seed (u++c::v) b) (clock u (c::v) n) (0+1)))
  rw [e,h.read,show 177+70*r=c.ticks by
    change 177+70*r=7+10*(15+6*r)+20+10*r
    omega]
  exact h.next.read.trans (Gate.nand_ok _ _)

def startup (f g : Machine) : Machine where
  state := joint f.state g.state
  out s _ := f.out s.1 (g.out s.2 false)
  next s _ := (f.next s.1 (g.out s.2 false),g.next s.2 (g.out s.2 false))

theorem startup_ok (f g : Machine) : (startup f g).source=f.run g.source := by
  have e (n : Nat) : (startup f g).feedback n =
      (show (startup f g).state.Val from (f.history g.source n,g.feedback n)) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Machine.feedback,ih,Machine.history,Machine.feedback];rfl
  funext i
  rw [Machine.source,e]
  rfl

theorem tail (u : List Cmd) :
    ∃ a p : Nat, 0<p ∧ a+p≤(startup reflect (build u)).state.count ∧ ∀ b,
      (∀ i : Int, i≤8-a → seed u b (i-p)=seed u b i) ∧
      (∀ i : Int, 21<i → seed u b i=false) := by
  obtain ⟨a,p,hp,bd,e⟩ := (startup reflect (build u)).periodic
  rw [startup_ok,reflect_ok] at e
  refine ⟨a,p,hp,bd,fun b => ⟨?_,?_⟩⟩
  · intro i hi
    rw [seed,seed,if_pos (by omega : i-p≤8),if_pos (by omega : i≤8),
      show (8-(i-↑p)).toNat=(8-i).toNat+p by omega]
    exact e _ (by omega)
  intro i hi
  rw [seed,if_neg (by omega),if_neg (by omega)]

end Rule30.Reflect
