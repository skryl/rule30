import Rule30.DoubleTapeRhythmRays

/-! At arbitrary register depth two evaluations on the same moving
rays use identical MUX helpers and disagree in a raw write. The
earlier input pair reverses two later decisions if put back. Neither
that two-cell change nor the intervening single-output-bit change
disturbs any lower register digit, at any subsequent time. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Rhythm
open Ruler
open Transit.Front (Rays)
set_option Elab.async false

/-- z is the earlier frame. y is the later frame on the very same
rays. r is the greatest ray on which the two frames disagree. -/
structure Comparison (z y : Row) (a r : Int) : Prop where
  change : Rightmost y z r
  earlier : Helper z a
  live : Core y a
  first : z (a+9)=true
  second : z (a+10)=true
  third : z (a+11)=false
  oldWrite : frame z 4 (a+5)=false
  newWrite : frame y 4 (a+5)=true
  rise : Rise y a 0

variable {x z y : Row} {a r : Int} {t k : Nat}

theorem Comparison.low (c : Comparison z y a r) : a+5≤r := by
  apply Int.le_of_not_gt
  intro gt
  have eq := (Ruler.front c.change 4).2 (a+5) gt
  rw [c.oldWrite,c.newWrite] at eq
  contradiction

theorem Comparison.exchange (c : Comparison z y a r) : Exchange y a :=
  c.live.exchange c.rise.1 c.rise.2

theorem Comparison.input (c : Comparison z y a r) :
    let w := restore y a
    w (a+9)=z (a+9) ∧ w (a+10)=z (a+10) ∧
    (∀ i, i≠a+9 → i≠a+10 → w i=y i) ∧
    Core w a ∧ signal w a 0=true ∧ signal w a 1=false := by
  exact ⟨(if_pos (.inl rfl)).trans c.first.symm,
    (if_pos (.inr rfl)).trans c.second.symm,
    fun _ h g => if_neg (not_or_intro h g),c.live.restore⟩

private theorem protectedInput (c : Comparison z y a r) (i : Int) (hi : r<i) :
    restore y a i=y i := by
  rw [restore]
  split
  next e =>
    rw [c.change.2 i hi]
    rcases e with rfl|rfl
    · exact c.first.symm
    exact c.second.symm
  rfl

private theorem protectedOutput (c : Comparison z y a r) (i : Int) (hi : r<i) :
    branch y a (i+5)=run y 5 (i+5) := by
  have low := c.low
  rw [branch]
  split
  · change Rule30.step _ _=Rule30.step _ _
    rw [Rule30.step,Rule30.step,flip,flip,flip,if_neg (by omega),if_neg (by omega),
      if_neg (by omega)]
  rw [flip,if_neg (by omega)]

theorem Comparison.preserved (c : Comparison z y a r) (t : Nat) (i : Int) (hi : r<i) :
    frame y t i=frame z t i ∧
    frame (restore y a) t i=frame y t i ∧
    frame (branch y a) t (i+5)=frame y (5+t) i := by
  refine ⟨(Ruler.front c.change t).2 _ hi,
    Ruler.same (a:=r+1) (fun j hj => protectedInput c j (by omega)) t i (by omega),?_⟩
  have e := Ruler.same (x:=branch y a) (y:=run y 5) (a:=r+6)
    (fun j hj => by
      have u := protectedOutput c (j-5) (by omega)
      rwa [Int.sub_add_cancel] at u) t (i+5) (by omega)
  rw [e,frame,frame,←run_add,show i+5+↑t=i+↑(5+t:Nat) by omega]

theorem Comparison.digits {rays : Nat → Int} (g : Rays x 1111 rays)
    (c : Comparison z y a (rays k)) (t i : Nat) (hi : i<k) :
    frame y t (rays i)=frame z t (rays i) ∧
    frame (restore y a) t (rays i)=frame y t (rays i) ∧
    frame (branch y a) t (rays i+5)=frame y (5+t) (rays i) :=
  c.preserved t _ (g.earlier hi)

theorem Core.compare (h : Core x a) {rays : Nat → Int} (g : Rays x 1111 rays)
    (k : Nat) :
    ∃ m≤12, ∀ n, ∃ i, n≤i ∧ i≤n+7 ∧
      let j := i+gap k m
      Comparison (Ruler.frame x (11*i)) (Ruler.frame x (11*j)) (a-11*j) (rays k) := by
  obtain ⟨m,lt,align⟩ := aligned k
  refine ⟨m,lt,?_⟩
  intro n
  obtain ⟨j,lo,hi,e⟩ := h.rise (n+gap k m)
  let i := j-gap k m
  have eq : i+gap k m=j := by unfold i;omega
  let b := a-11*j
  let y := Ruler.frame x (11*j)
  refine ⟨i,by omega,by omega,?_⟩
  dsimp only
  rw [eq]
  have shift : a-11*i-11*gap k m=b := by unfold b;omega
  obtain ⟨_,old,p,q,s⟩ := (h.frame i).old align
  rw [shift] at old p q s
  have live : Core y b := h.frame j
  have rise : Rise y b 0 := by
    unfold Rise y b
    rw [clockShift,clockShift,Nat.add_zero]
    exact e
  have low : data y b=false := live.write.2.1.symm.trans rise.1
  have high : data (Ruler.frame x (11*i)) b=true := by
    rw [data,p,q]
    rfl
  have change := changed g k m (11*i)
  rw [←Nat.mul_add,eq] at change
  exact ⟨change,old,live,p,q,s,old.write.trans (by rw [high];rfl),
    live.helper.write.trans (by rw [low];rfl),rise⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Rhythm
