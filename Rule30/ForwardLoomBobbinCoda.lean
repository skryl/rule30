import Rule30.ForwardLoomBobbinCodaSchedule

/-! The same finite suffix counts on both inputs and dispatches
the last generated high bit to either prescribed FIFO state. The
cleanup durations can be identical, independently of the targets. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear.Counter.Coda
open HiddenTile.Ivy.Fifo (Word line)
open Exit (rounds rest program)
set_option Elab.async false

theorem count (n : Nat) (u : Tape) (a : Bool) (m : Nat) (h : m+1<rounds n) :
    let t := date n u (m+1)
    let i := Ring.stage m
    let c := value (a,true) m
    let w := raw n u a
    field w (t+low i)=some c.2 ∧ field w (t+high i)=some c.1 ∧
      phase (t+low i)=2 ∧ phase (t+high i)=2 := by
  obtain ⟨_,p,e⟩ := runs n u a (m+1) (Nat.le_of_lt h)
  rw [Exit.entry,if_neg (by omega)] at p
  have z := Exit.bits (Ring.stage m) (a,true) e
  rw [state] at z
  dsimp only
  refine ⟨z.1,z.2,?_⟩
  rw [Drift.phase_sum,Drift.phase_sum,p]
  exact (dates (Ring.stage m)).2.2.2

theorem decision (n : Nat) (u : Tape) (a : Bool) :
    let t := date n u (rounds n)
    let w := raw n u a
    field w (t+277)=some false ∧ field w (t+8377)=some a ∧ phase (t+8377)=3 := by
  obtain ⟨_,p,e⟩ := fourth n u a
  have z := Exit.bits 0 (a,true) e
  rw [show data 0 (a,true)=(a,false) by cases a <;> rfl] at z
  dsimp only
  refine ⟨z.1,z.2,?_⟩
  rw [Drift.phase_sum,p]
  rfl

theorem entered (n : Nat) (u : Tape) (a : Bool) :
    turns (scan 0 (raw n u a)) (rounds n)=⟨4,Exit.digits a++u⟩ := by
  obtain ⟨t,p,e⟩ := fourth n u a
  have g := scan.write 1 (cell 0 false (a,true))
  rw [cellLength] at g
  have f : (scan 1 (cell 0 false (a,true))).write=1 := g
  have k := final n u
  rw [send] at k
  rw [←Fifo.exact,t,read,p,e,scan.append,f,k]
  rfl

theorem arrival (n : Nat) (u v : Tape) (a : Bool) :
    turns (scan 0 (raw n (program u v) a)) (rounds n+5)=
      ⟨Exit.last a,rest a++(if a then v else u)⟩ := by
  rw [turns.add,entered,Exit.choose]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem packet_size (a : Bool) (r : Digit) : (Exit.packet a r).length≤68 := by
  decide +revert +kernel

theorem bank_size (a : Bool) (w : Tape) :
    (w.flatMap (Exit.packet a)).length≤68*w.length := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons r w ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    have b := packet_size a r
    omega

def connects (x y : State) (s t : Tape) :=
  program (Recover.suffix (Exit.last false) (rest false) s x)
    (Recover.suffix (Exit.last true) (rest true) t y)

variable {s t : Tape} {m : Nat}

theorem dispatch (x y : State) (n : Nat) (a : Bool)
    (f : Recover.Ready (Exit.last false) (rest false) s) (g : Recover.Ready (Exit.last true) (rest true) t)
    (i : s.length+1=m) (j : t.length+1=m) :
    turns (scan 0 (raw n (connects x y s t) a)) (rounds n+5+m)=if a then y else x := by
  rw [turns.add,connects,arrival]
  cases a
  · rw [←i]
    exact Recover.reset f x
  rw [←j]
  exact Recover.reset g y

theorem length (x y : State) (n : Nat) (a : Bool) (i : s.length+1=m) (j : t.length+1=m) :
    (raw n (connects x y s t) a).length≤
      15320+300*(2*(n+1)+1)^3+204000*((m+1)/2)^3+8500*(x.ones.length+y.ones.length) := by
  have b (z : Bool) (v : Tape) (d : State) (h : v.length+1=m) :
      ((Recover.suffix (Exit.last z) (rest z) v d).flatMap (Exit.packet z)).length≤
        68*(60*((m+1)/2)^3+5*d.ones.length) := by
    rw [←h]
    exact Nat.le_trans (bank_size ..) (Nat.mul_le_mul_left _ (Recover.size ..))
  have q := b false s x i
  have p := b true t y j
  have r := raw_size n (connects x y s t) a
  rw [connects,program,List.length_append] at r
  unfold connects program
  omega

def wait := max (Recover.time (rest false)) (Recover.time (rest true))

theorem synchronized (h : wait≤m) :
    ∃s t : Tape, s.length+1=m ∧ t.length+1=m ∧ ∀(x y : State) n a,
      turns (scan 0 (raw n (connects x y s t) a)) (rounds n+5+m)=if a then y else x := by
  rw [wait,Nat.max_le] at h
  obtain ⟨s,i,f⟩ := Recover.schedule (Exit.last false) (rest false) m h.1
  obtain ⟨t,j,g⟩ := Recover.schedule (Exit.last true) (rest true) m h.2
  exact ⟨s,t,i,j,fun x y n a=>dispatch x y n a f g i j⟩

theorem exhaustion (x y : Word) (h : wait≤m) :
    ∃s t : Tape, s.length+1=m ∧ t.length+1=m ∧ ∀n a,
      (∃k,line source (raw n (connects (scan 0 x) (scan 0 y) s t) a) k=[]) ↔
        ∃k,line source (if a then y else x) k=[] := by
  obtain ⟨s,t,i,j,e⟩ := synchronized h
  refine ⟨s,t,i,j,?_⟩
  intro n a
  rw [halt,halt,Depth.drop _ (rounds n+5+m),e]
  cases a <;> rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Gear.Counter.Coda
