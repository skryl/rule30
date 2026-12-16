import Rule30.DoubleRelayBobbinTrackLatchJitterTapePair

/-! A successful direct inspection returns the opening tape, exact
command distance and closing tape. Its latency has an exact formula. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Jitter.Adjacent.Tape.Pair
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
set_option Elab.async false

def inspect (s : Bool) (d : Nat) : Option (Word × Nat × Word) :=
  (read s d).bind fun u => (advance s u d).map fun v => (u,count s u d,v)

abbrev Ready (s : Bool) (z : Nat) (u v : Word) :=
  u.length+2≤z ∨ s=true ∧ u.length+1=z ∧ v.headD false=false

variable {s : Bool} {d z : Nat} {u v : Word}

private theorem divisibility (a b m : Nat) : 2^a∣2^b*(2*m+1) ↔ a≤b := by
  constructor
  · intro h
    apply Nat.le_of_not_lt
    intro k
    have f := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show b+1≤a from k)) h
    obtain ⟨j,g⟩ := f
    rw [Nat.pow_succ,Nat.mul_assoc] at g
    have := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos b) g
    omega
  intro h
  exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow _ h) _

theorem timing (h : Relation s d z u v) (live : v≠[]) :
    Fits (payment s d) u ↔ Ready s z u v := by
  rw [Fits,h,Ready]
  cases s
  · have g := Queue.twice v
    rw [show Queue.body v+bias false=2*(Queue.body v/2)+1 by simp [bias];omega,divisibility]
    simp
    omega
  obtain ⟨b,w,rfl⟩ := List.exists_cons_of_ne_nil live
  have g := Queue.twice w
  cases b
  · rw [show Queue.body (false::w)+bias true=2^3*(2*(Queue.body w/2)+1)
      by simp [Queue.body,bias];omega,←Nat.mul_assoc,←Nat.pow_add,divisibility]
    simp
    omega
  rw [show Queue.body (true::w)+bias true=2^1*(2*(2*Queue.body w+2)+1)
    by simp [Queue.body,bias];omega,←Nat.mul_assoc,←Nat.pow_add,divisibility]
  simp
  omega

theorem snapshot (h : Relation s d z u v)
    (same : z<u.length → Queue.body (u.drop z)%16=Queue.body v%16) (live : v≠[]) :
    inspect s d=if Ready s z u v then some (u,z,v) else none := by
  unfold inspect read
  by_cases p : Ready s z u v
  · rw [if_pos p,(parses _ _).mpr ((timing h live).mpr p),Option.some_bind,
      advanced h,counted h]
    rfl
  rw [if_neg p]
  cases q : invert (payment s d) with
  | none => rfl
  | some w =>
    have t := (parses _ _).mp q
    have a := unique h same t
    exact (p ((timing h live).mp (a.symm ▸ t))).elim

variable {p : CTS.Program} {w : Word} {k t : Nat}

theorem common (p : CTS.Program) (w : Word) (l : k<t)
    (left : t-k<(line p w k).length) :
    Queue.body ((line p w k).drop (t-k))%16=Queue.body (line p w t)%16 := by
  let z := t-k
  let v := line p w k
  let x := iterateSource CTS.next (CTS.initial p w) k
  let u := Code.emit x.phase (v.take z)
  have c : line p w t=v.drop z++u := by
    have y := Code.passBy x.phase (v.take z) (v.drop z)
    rw [List.take_append_drop,List.length_take,Nat.min_eq_left (Nat.le_of_lt left)] at y
    change (iterateSource CTS.next (CTS.initial p w) t).tape=_
    rw [show t=k+z by unfold z;omega,Code.plus]
    exact congrArg CTS.Config.tape y
  have d : (v.drop z)≠[] := by
    rw [←List.length_pos_iff,List.length_drop]
    exact Nat.sub_pos_of_lt left
  obtain ⟨b,m,g⟩ := List.exists_cons_of_ne_nil d
  change Queue.body (v.drop z)%16=_
  rw [c,g,List.cons_append,Queue.body,Queue.body]
  have := Queue.twice m
  have := Queue.twice (m++u)
  omega

variable {P y : Word} {H : Prop} {r g : Nat → Nat} {a e i j : Nat}
variable (h : Emitter P y H) (b : ∀m,r m<r (m+1))
variable (err : Accurate s (table P) r e (dates s (table P) (Weave.input y) r a e) g)
include h b err

theorem exact (l : i<j) :
    let x := line (table P) (Weave.input y) (r i)
    let z := r j-r i
    let v := line (table P) (Weave.input y) (r j)
    inspect s (elapsed s g i j)=if Ready s z x v then some (x,z,v) else none :=
  snapshot (related h b err l) (common _ _ (Nat.lt_of_lt_of_le (b i)
    (Missing.ordered b _ _ l))) (h.ongoing _)

theorem restart (i j : Nat) (l : i+(line (table P) (Weave.input y) (r i)).length+2≤j) :
    inspect s (elapsed s g i j)=some (line (table P) (Weave.input y) (r i),
      r j-r i,line (table P) (Weave.input y) (r j)) := by
  have u := Strobe.Cache.distance b (show i≤j by omega)
  rw [exact h b err (show i<j by omega),if_pos (by left;omega)]

end Rule30.DoubleRelay.Bobbin.Track.Latch.Jitter.Adjacent.Tape.Pair
