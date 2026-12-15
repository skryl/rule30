import Rule30.CompassGrowthCounterCursorSize

/-!
A single instruction raises the required level by at most two.
The next radix is thus at most four times the current one. This
bounds the ordinary post-write countdown by 256 times the span.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Fast

variable {k : Nat} (p : Program k)

theorem ratio (c : State k) (w : Nat) :
    let v := 2*date p w c+2
    date p v (Two.step p c)<256*v := by
  let v := 2*date p w c+2
  let j := 2*offset k w (total c)+level k (total c)+1
  let d := Two.step p c
  let y := 2*offset k v (total d)+level k (total d)+1
  have g : 2^(4*j+1)≤2*date p w c ∧ 2*date p w c<2^(4*j+2) := span p w c
  have a : 2^(4*j+1)≤v := by unfold v;omega
  have b : v<2^(4*j+3) := by
    have z := Nat.two_pow_pos (4*j+1)
    rw [Nat.pow_succ _ (4*j+2)]
    have f : 2^(4*j+2)=2^(4*j+1)*2 := Nat.pow_succ _ _
    unfold v
    omega
  have x : v≠0 := by unfold v;omega
  have f : v.log2/4=j := by
    have := (Nat.le_log2 x).mpr a
    have := (Nat.log2_lt x).mpr b
    omega
  have l : level k (total d)≤j+1 := by
    have h : level k (total d)≤level k (total c)+2 := gain p c
    unfold j
    omega
  have r : y≤j+2 := by unfold y offset;omega
  have s : 2*date p v d<2^(4*y+2) := (span p v d).2
  have e := Nat.pow_le_pow_right (by decide : 0<2) (show 4*y+2≤(4*j+1)+9 by omega)
  rw [Nat.pow_add _ (4*j+1) 9,show 2^9=512 by decide] at e
  change date p v d<256*v
  omega

theorem small (c : State k) (n : Nat) :
    let v := post (state p (initial p c) n)
    jump p v<256*v.width := by
  let u := state p (initial p c) n
  let v := post u
  have h : Holds p (source p c n) u := (trajectory (installed p c) n).1
  obtain ⟨w,y⟩ := canonical p c n
  have z : u.width=2*date p w (source p c n) := y
  have b := h.recovered (signal p u)
  rw [unchanged] at b
  have g : v.width=u.width+2 := b.1
  have e : accepts p v=true := (loop p c n).2.1
  have j : relay p v=Two.step p (source p c n) := h.step.2.2.2.1
  change jump p v<256*v.width
  rw [jump,if_pos e,j,g,z]
  exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (ratio p _ _)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Fast

namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored

variable {k : Nat} (p : Program k) (c : State k)

theorem small (n : Nat) :
    let v := visit (input p c) n
    jump v<256*v.width := by
  have h := installed p c
  have g := (h.trajectory n).1
  dsimp only
  rw [visit,started,jump,g.access,(h.paths n).1]
  exact Fast.small (program p) (save p c) n

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored
