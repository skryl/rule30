import Rule30.QuickLifetimeSampleRun

/-!
The branch timing is endogenous. Every 54 ticks, the bit read
on the previous pass meets site 10 of the evolving row. One fixed
eight-cell detector fires once or twice, according to that NOR.
-/
namespace Rule30.Quick.Seven.Sampler
open Lifetime (InBox change storeBit)

def rest (t : Nat) := schedule (24+t)
def resume (x : Nat) := Decade.word x rest 30
def cycle (x : Nat) := resume (word x 24)
def output (x : Nat) := (word x 24).testBit 6
def operand (x : Nat) := (word x 19).testBit 9

variable {v : Bool} {x : Nat} {u : Row}

theorem restored (h : InBox x (rear v 0)) :
    InBox (resume x) (front v 0) ∧ run (frame 24 x) 30=row (resume x) := by
  have p (d : Nat) (l : d≤30) :
      InBox (Decade.word x rest d) (rear v d) ∧
        run (frame 24 x) d=frame (24+d) (Decade.word x rest d) := by
    induction d with
    | zero => exact ⟨h,rfl⟩
    | succ d ih =>
      obtain ⟨q,e⟩ := ih (by omega)
      have b := rear_step q l
      refine ⟨b.2,?_⟩
      rw [run,e,tick b.1 (by omega)]
      rfl
  have a := p 30 (by decide)
  rw [rear_end] at a
  exact a

theorem word_gate (h : InBox x (front v 0)) :
    sample (row x)=operand x ∧ result (row x)=output x ∧ output x=nor v (operand x) := by
  have a : Ready v (row x) := ⟨_,h,rfl⟩
  have p := (computed a).2.2.2.symm
  rw [(checked h 24 (by decide)).2] at p
  have q : sample (row x)=operand x := by rw [sample,(checked h 19 (by decide)).2];rfl
  have y : result (row x)=output x := p
  exact ⟨q,y,by rw [←y,result,(data a).1,q]⟩

theorem keep (h : InBox x (front v 0)) :
    InBox (cycle x) (front (output x) 0) ∧ run (row x) 54=row (cycle x) := by
  obtain ⟨q,g⟩ := checked h 24 (by decide)
  have p := merge q (output x)
  have y : storeBit (word x 24) (output x)=word x 24 := by rw [storeBit,output,if_pos rfl]
  rw [y] at p
  rw [show 54=24+30 by decide,run_add (t:=24),g]
  exact restored p

theorem edited (h : Ready v u) (w : Bool) :
    let z := change (run u 24) w
    (∀ t, t<30 → (Life.late.fires (run z t) ↔ t=mark w)) ∧
    Ready w (run z 30) ∧ run z 30 7=w ∧ run z 30 9=w ∧
    run z 84 7=nor w (run z 49 10) := by
  have p := select h w
  have a := restore p
  have g := (computed a).2.2.2
  have b := (data (next a)).1
  rw [result,(data a).1,sample] at b
  dsimp only
  rw [show 84=30+54 by decide,show 49=30+19 by decide,run_add _ 30 54,run_add _ 30 19]
  exact ⟨report p,a,(data a).1,(data a).2,b⟩

theorem valid (h : Ready v u) (k : Nat) :
    Ready (run u (54*k) 7) (run u (54*k)) := by
  induction k with
  | zero => rw [Nat.mul_zero,run,(data h).1];exact h
  | succ k ih =>
    rw [Nat.mul_succ,run_add]
    have q := next ih
    rw [(data q).1]
    exact q

structure Loop (u : Row) : Prop where
  copy : u 9=u 7
  actual : Gate (run u 19) (u 7) (run u 19 10)
  replace : ∀ b, Gate (poke (run u 19) b) (u 7) b
  feedback : run u 54 7=nor (u 7) (run u 19 10)
  branch : ∀ t, t<54 → (Life.late.fires (run u t) ↔
    ((t=22 ∨ t=52) ∧ run u 54 7=true) ∨ (t=37 ∧ run u 54 7=false))
  register : ∀ w,
    let z := change (run u 24) w
    (∀ t, t<30 → (Life.late.fires (run z t) ↔ t=mark w)) ∧
    Ready w (run z 30) ∧ run z 30 7=w ∧ run z 30 9=w ∧
    run z 84 7=nor w (run z 49 10)

theorem running (h : Ready v u) : Loop u := by
  have y := (data h).1
  refine ⟨(data h).2.trans y.symm,?_,?_,(data (next h)).1,?_,edited h⟩
  · rw [y];exact (read h).1
  · rw [y];exact (read h).2
  intro t l
  rw [(data (next h)).1]
  exact signal h t l

theorem forever (h : Ready v u) (k : Nat) : Loop (run u (54*k)) :=
  running (valid h k)

theorem transition (h : Ready v u) (k : Nat) :
    run u (54*(k+1)) 7=nor (run u (54*k) 7) (run u (54*k+19) 10) := by
  rw [Nat.mul_succ,run_add,run_add]
  exact (forever h k).feedback

end Rule30.Quick.Seven.Sampler
