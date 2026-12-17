import Rule30.TrackRideLate

/-! A physical bit for the phase, separate from every tape contact.
The western pulse of a permanently unoccupied rail marks the
phase change at generation 2d+2. On the register one phase bit feeds
the next X1, and the next phase bit feeds all three Y highs. -/
namespace Rule30.TrackRide
open DoubleRelay.Bobbin
open TrackBrake (clock phase trim depth raw)
open TrackGraft (flip)
open RightMemory (Ready)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

def flag (d j : Nat) : Int :=
  if j<boundary d then whereAt d (2^d) 0-↑(date d j)
  else (-3:Int)+↑((j-boundary d)/2:Nat)+(if phase j then 1 else 10)

def indicator (x : Row) (d j : Nat) := run x (date d j) (flag d j)

variable {x : Row} {z : Int} {d j : Nat} {w : Word} {b : Bool}

theorem depth_exact (d : Nat) : depth (d+1+1) (2^d)=d := by
  have v : d≤depth (d+1+1) (2^d) :=
    (TrackBrake.layer _ _ _ (by omega)).mpr ⟨1,by rw [Nat.mul_one]⟩
  apply Classical.byContradiction
  intro ne
  obtain ⟨i,g⟩ := (TrackBrake.layer (d+1+1) (d+1) (2^d) (by omega)).mp (by omega)
  rw [Nat.pow_succ,Nat.mul_assoc] at g
  have p := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos d)
    ((Nat.mul_one (2^d)).trans g)
  omega

theorem early_flag (l : w.length=2^d*3) (u : j<boundary d) :
    indicator (row d w) d j=decide (2*d+2≤j) := by
  have gt := Nat.two_pow_pos d
  have h := region (d:=d) (known w (2^d) (by omega))
    (by rw [index,Nat.pow_succ];omega) (by decide : 0<12)
  rw [depth_exact,show raw (letter w (2^d)) 0=false by
    cases letter w (2^d) <;> rfl] at h
  have a := TrackBrake.cone (x:=row d w) (y:=TrackBrake.lane false (TrackBrake.release d))
    (j:=0) (t:=clock j) (a:=whereAt d (2^d) 0)
    (by intro i v r;exact h _ (by unfold boundary at u;unfold TrackBrake.stop clock at *;omega) (by omega))
  rw [Int.add_zero,TrackBrake.view] at a
  rw [indicator,flag,if_pos u,before u,a]
  by_cases q : j≤2*d+1
  · rw [decide_eq_false (by omega),TrackBrake.untouched _ _ _ _
      (by unfold TrackBrake.release clock;omega) (by omega),
      TrackBrake.running false j 0 (by decide)]
    cases phase j <;> rfl
  obtain ⟨r,rfl⟩ : ∃r,j=2*d+2+r := ⟨j-(2*d+2),by omega⟩
  have z := TrackBrake.cleared false d r 16 (by decide)
  rw [TrackBrake.back,show (16:Int)-16=0 by decide] at z
  rw [z,decide_eq_true (by omega)]
  cases phase (2*d+2+r) <;> rfl

def phase_transfer (x : Row) (j : Int) :=
  let y := run x 5
  x (j+1)=true ∧ y (j+10)=true ∧
  run (flip x (j+1)) 5 (j+5)=false ∧
  run (flip x (j+6)) 5 (j+10)=false ∧
  run (flip y (j+10)) 5 (j+9)=false ∧
  run (flip y (j+10)) 5 (j+10)=false ∧
  run (flip y (j+10)) 5 (j+7)=false

private theorem table : ∀r : Fin 128,
    let u := opening r.val
    let v := TrackBrake.iterate u 5
    let f := TrackBrake.iterate (v ^^^ (1 <<< 18)) 5
    u.testBit 4=true ∧ v.testBit 18=true ∧
    (TrackBrake.iterate (u ^^^ (1 <<< 4)) 5).testBit 13=false ∧
    (TrackBrake.iterate (u ^^^ (1 <<< 9)) 5).testBit 18=false ∧
    f.testBit 22=false ∧ f.testBit 23=false ∧ f.testBit 20=false := by decide +kernel

theorem causal_flag (h : Ready x z true) : phase_transfer x z := by
  obtain ⟨r,f⟩ := register h
  have g := f.advance 5
  have a := (f.edit 4 (z+1) (by omega)).advance 5
  have b := (f.edit 9 (z+6) (by omega)).advance 5
  have c := (g.edit 18 (z+10) (by omega)).advance 5
  unfold phase_transfer
  dsimp only
  rw [f.at_site 4 (z+1) (by omega) (by decide) (by decide),
      g.at_site 18 (z+10) (by omega) (by decide) (by decide),
      a.at_site 13 (z+5) (by omega) (by decide) (by decide),
      b.at_site 18 (z+10) (by omega) (by decide) (by decide),
      c.at_site 22 (z+9) (by omega) (by decide) (by decide),
      c.at_site 23 (z+10) (by omega) (by decide) (by decide),
      c.at_site 20 (z+7) (by omega) (by decide) (by decide)]
  exact table r

theorem Line.flags (h : Line x d b) :
    run x (pivot d) (-2)=true ∧ run (run x (pivot d)) 5 7=b := by
  have a := h.arrive.2.advance 11
  have e := a.advance 5
  rw [duration,run_add _ (prepare d),a.at_site 38 (-2) (by decide) (by decide) (by decide),
    e.at_site 52 7 (by decide) (by decide) (by decide)]
  cases b <;> decide +kernel

end Rule30.TrackRide
