import Rule30.CompassGrowthCounterDelayTime

/-!
Two initial rows for the same stored program. The extent and all
decoded instructions agree. A single bit below the active address
changes the duration of a freely chosen later instruction.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Delay
open Scale.Fresh (Ready)

theorem logarithm (k : Nat) : (limit k).log2+1=size k := by
  have s : 0<size k := by unfold size Two.Ray.ROM.length;omega
  have z := base k
  have p := Nat.two_pow_pos (size k-1)
  have e : 2^size k=2^(size k-1)*2 := by
    rw [←Nat.pow_succ,show (size k-1).succ=size k by omega]
  have a : limit k≠0 := by omega
  have b := (Nat.log2_lt a).mpr (show limit k<2^size k by omega)
  have d := (Nat.le_log2 a).mpr (show 2^(size k-1)≤limit k by omega)
  omega

theorem parity {k : Nat} (e : k%2=0) : Fast.Delay.Even (limit k) := by
  apply Fast.Delay.even
  right
  rw [logarithm]
  unfold size Two.Ray.ROM.length Two.Ray.ROM.span
  simp [Nat.add_mod,Nat.mul_mod,e]

variable {k : Nat} (p : Program k) (c : State k) (n : Nat)

def address := Fast.Delay.tap (program p) (save p c) n

def row (b : Bool) :=
  if b then Fast.Delay.other (program p) (save p c) n
  else Fast.Delay.seed (program p) (save p c) n

theorem live (e : k%2=0) (b : Bool) : Live p c (row p c n b) := by
  cases b with
  | false => exact (Fast.Delay.started _ _ n).holds
  | true => exact Fast.Delay.alternative _ _ _ (parity e)

theorem extent (b : Bool) : (row p c n b).width=(row p c n b).bound := by
  cases b with
  | false => exact (Fast.measured_at (program p) (2^(4*n)) (save p c)).1
  | true => exact (Fast.Delay.shadow (program p) (save p c) n).width

theorem support (e : k%2=0) (b : Bool) :
    Ready (row p c n b).data (-↑(row p c n b).bound) := by
  rw [←extent]
  obtain ⟨_,g⟩ := live p c n e b
  exact g.ready

theorem top (b : Bool) : Clock.Top (row p c n b).data := by
  have a : Clock.Top (Fast.Delay.seed (program p) (save p c) n).data := by
    rw [(Fast.Delay.started (program p) (save p c) n).synced.2]
    exact Clock.one.after _
  cases b with
  | false => exact a
  | true =>
    have l := (Fast.Delay.interior (program p) (save p c) n).2
    change Clock.Top (replace _ _ _)
    refine ⟨?_,?_⟩
    · rw [replace,if_neg (by omega),a.1]
    intro i hi
    rw [replace,if_neg (by omega),a.2 _ hi]

theorem pair :
    let u := row p c n false
    let v := row p c n true
    let j := address p c n
    v.bound=u.bound ∧ -(u.bound:Int)<j ∧ j<0 ∧
      v.data j=(!u.data j) ∧ ∀ i, i≠j → v.data i=u.data i := by
  have e := Fast.Delay.interior (program p) (save p c) n
  have l := (Fast.Delay.shadow (program p) (save p c) n).width
  have a : (row p c n true).width=(row p c n false).width := l
  refine ⟨?_,?_,e.2,?_,?_⟩
  · rw [←extent,←extent,a]
  · rw [←extent]
    exact e.1
  · change replace _ _ _ _=_
    rw [address,replace,if_pos rfl]
    rfl
  intro i hi
  change replace _ (address p c n) _ i=_
  rw [replace,if_neg hi]
  rfl

theorem through (e : k%2=0) (i : Nat) (l : i≤n) :
    let u := row p c n false
    let v := row p c n true
    let r := post (state u i)
    let s := post (state v i)
    elapsed v i=elapsed u i ∧ bit s=bit r ∧ report s=report r ∧ relay s=relay r ∧
      (accepts s=true ↔ i<n) := by
  have a := live p c n e false
  have b := live p c n e true
  obtain ⟨t,_,_,_,_,f⟩ :=
    Fast.Delay.before (program p) (save p c) n (parity e) i l
  obtain ⟨_,x,y,z,_⟩ := a.visits i
  obtain ⟨_,x',y',z',_⟩ := b.visits i
  have h := (b.trajectory i).1
  dsimp only
  rw [(a.paths i).2,(b.paths i).2,y,y',x,x',z,z',accepts,h.access,(b.paths i).1]
  exact ⟨t,rfl,rfl,rfl,f⟩

theorem delayed (e : k%2=0) :
    let u := row p c n false
    let v := row p c n true
    elapsed u (n+1)<elapsed v (n+1) := by
  dsimp only
  rw [((live p c n e false).paths _).2,((live p c n e true).paths _).2]
  exact (Fast.Delay.delayed (program p) (save p c) n (parity e)).2.2.2.2

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Delay
