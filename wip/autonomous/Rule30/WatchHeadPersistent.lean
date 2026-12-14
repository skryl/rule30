import Rule30.WatchHeadRead

/-!
Any nonempty gate train may repeat. In the inverter example a change
to just site 51 of any stored zero persists through every later read,
rewrite and register reset.
-/
namespace Rule30.Watched.Control.Motion.Head.Hidden

open FeedRail Vault

theorem every {x : Nat} {b : Bool} (h : Live x b)
    (us vs : List Gate) (f : Gate) (k : Nat) :
    let fs := us++f::vs
    let m := sensor.text fs
    let a := sensor.text us
    let z := frame (sensor.forever fs x) (k*m.steps+a.steps) (k*m.span+a.span)
    Record z f (Head.compute us (repeatValue fs b k)) := by
  have t := Drive.visit (d:=sensor) (x:=x) (b:=b) h us vs f k
  have g (fs : List Gate) : fs.map sensor.meaning=fs := List.map_id _
  dsimp only at t ⊢
  rw [g,g] at t
  obtain ⟨y,u,e⟩ := t
  rw [e]
  exact record u _ _

def flipBit : Gate := fun b => !b

theorem inverter : (block flipBit).steps=920 ∧ (block flipBit).span=328 := by
  have a : Duet.program [gate flipBit]=[.turn,.turn] := by decide +kernel
  rw [(performance flipBit).1,(performance flipBit).2,Duet.duration,Duet.travel,Duet.text,a]
  decide +kernel

def loop (x : Nat) := (block flipBit).source x

private theorem positive : 0<(block flipBit).span := by rw [inverter.2];decide

theorem fixed :
    let m := block flipBit
    ∃ a p : Nat, ∃ gt : 0<p, a+p≤m.margin+2^(2*m.steps) ∧
      ∀ (x : Code Nat) (w : List Bool), (m.code a p gt x).row w=loop (x w) := by
  obtain ⟨a,p,u,v,g⟩ := Block.fixed positive (cycle (live false 0) flipBit).1
  exact ⟨a,p,u,v,g⟩

def phase (b : Bool) (n : Nat) := b ^^ decide (n%2=1)

private theorem value_at {x : Nat} {b : Bool} (h : Live x b) (k : Nat) :
    Live ((block flipBit).payload x k) (phase b k) := by
  induction k with
  | zero => simpa [Block.payload,phase] using h
  | succ k ih =>
    have t : phase b (k+1)=flipBit (phase b k) := by
      by_cases e : k%2=1
      · simp [phase,flipBit,e,show (k+1)%2=0 by omega]
      simp [phase,flipBit,e,show (k+1)%2=1 by omega]
    rw [Block.payload,t]
    exact (cycle ih _).2

theorem again {x : Nat} {b : Bool} (h : Live x b) (k : Nat) :
    ∃ y,Live y (phase b k) ∧ frame (loop x) (k*920) (k*328)=loop y := by
  have v := Block.repeats (x:=x) positive (fun i => (cycle (value_at h i) _).1) k
  rw [inverter.1,inverter.2] at v
  exact ⟨_,value_at h k,v⟩

theorem recurrent {x : Nat} {b : Bool} (h : Live x b) (k : Nat) :
    Record (frame (loop x) (k*920) (k*328)) flipBit (phase b k) := by
  obtain ⟨y,u,e⟩ := again h k
  have a := record u flipBit (block flipBit).loop
  rw [Block.close positive] at a
  rw [e]
  exact a

theorem lasting {x : Nat} (h : Live x false) (k j : Nat) :
    let z := frame (loop x) ((2*k)*920) ((2*k)*328)
    let y := Watched.flip z 51
    Record (frame z (j*920) (j*328)) flipBit (phase false j) ∧
    Record (frame y (j*920) (j*328)) flipBit (phase true j) := by
  obtain ⟨u,g,e⟩ := again h (2*k)
  rw [show phase false (2*k)=false by simp [phase]] at g
  have a : Watched.flip (loop u) 51=loop (alter u) := Vault.alternate _ _
  dsimp only
  rw [e,a]
  exact ⟨recurrent g j,recurrent (altered g) j⟩

end Rule30.Watched.Control.Motion.Head.Hidden
