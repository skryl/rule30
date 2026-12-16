import Rule30.ForwardLoomBobbinPin

/-! Following a single diagnostic change, every later register
and all five ordinary head contacts agree with the natural run
that really wrote Z. The command tape is unchanged. -/
namespace Rule30.ForwardLoom.Bobbin
open HiddenTile.Holly.Home.Nine
open HiddenTile.Holly.Home.Nine.Seven (Tap raw)
open HiddenTile.Ivy.Fifo (line)

variable {x : Row} {d l : Nat}

theorem later (x : Row) (d r l t : Nat) :
    test x d r l (pin d r l+t)=run (patch x d r l) t := by
  rw [test,if_neg (by omega),Nat.add_sub_cancel_left]

theorem since (x : Row) (d r l k : Nat) (a : span d+l≤k) :
    test x d r l (base d r+stride*k)=run (patch x d r l) (stride*(k-(span d+l))) := by
  rw [test,if_neg (by unfold pin atPin stride;omega)]
  rw [show base d r+stride*k-pin d r l=stride*(k-(span d+l)) by
    unfold pin atPin stride;omega]

theorem Ready.follows (g : Ready x d .x) (r : Nat) (a : l≤pads d)
    (k : Nat) (q : span d+l≤k) :
    Aligned (test x d r l (base d r+stride*k)) (feed d) (7*k) (code (track d .w k)) := by
  rw [since _ _ _ _ _ q]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le q
  have h := Aligned.after (g.exchange r a).2 (7*m)
  rw [orbit,period,show 12287*(7*m)=stride*m by unfold stride;omega] at h
  rw [Nat.add_sub_cancel_left,←computed,Nat.mul_add,Program.combine,Nat.zero_add,
    computed,Bobbin.lap,early (by decide) (by unfold span;omega)]
  exact h

theorem Ready.subsequent (g : Ready x d .x) (r : Nat) (a : l≤pads d)
    (k : Nat) (q : span d+l≤k) (i : Mode) :
    shows (test x d r l (base d r+stride*k)) (code i) ↔ i=track d .w k := by
  rw [observed (g.follows r a k q),unique]

theorem Ready.remaining (g : Ready x d .x) (r : Nat) (a : l≤pads d)
    (k : Nat) (q : span d+l≤k) (i : Mode)
    (u : shows (test x d r l (base d r+stride*k)) (code i)) :
    tape d (k%span d) i=line source (seed d .w) (5*k) := by
  rw [(g.subsequent r a k q i).mp u,exact]

def seen (z : Nat → Row) (t : Nat) (p : Tap) := z (t+(952+p.1)) (-784+p.2)

theorem Ready.observation (g : Ready x d .x) (r : Nat) (a : l≤pads d)
    (k : Nat) (q : span d+l≤k) (p : Tap) (h : Bounds p) :
    seen (test x d r l) (base d r+stride*k) p=Seven.sample (code (track d .w k)) p := by
  have b := (g.follows r a k q).ready
  rw [probe] at b
  rw [←capture b _ h,raw,since _ _ _ _ _ q,←run_add,seen,test,if_neg
    (by unfold pin atPin stride;omega)]
  rw [show base d r+stride*k+(952+p.1)-pin d r l=stride*(k-(span d+l))+(952+p.1) by
    unfold pin atPin stride;omega]

theorem Ready.readBack (g : Ready x d .x) (r : Nat) (a : l≤pads d)
    (k : Nat) (q : span d+l≤k) (s : Fin 5) :
    seen (test x d r l) (base d r+stride*k) (readAt (final d k) s)=
      tip (line source (seed d .w) (5*k+s.val)) := by
  rw [g.observation r a k q _ (bounds _ _).1,(inputs _ _ _).1,reading]
  rfl

theorem Ready.used (g : Ready x d .x) (r : Nat) (a : l≤pads d) :
    let k := span d+pads d
    seen (test x d r l) (base d r+stride*k) (readAt true 3)=true ∧
    seen (test x d r l) (base d r+stride*k) (strobeAt true 3)=true ∧
    input (run x (base d r)) d k 3=false := by
  intro k
  have h : span d+l≤k := by unfold k;omega
  have z : track d .w k=.z := by
    unfold k
    rw [Bobbin.lap,early (by decide) (by unfold span;omega)]
    rfl
  have y : track d .x k=.y := by
    unfold k
    rw [Bobbin.lap,early (by decide) (by unfold span;omega)]
    rfl
  have f : final d k=true := by
    unfold final k
    rw [Nat.add_mod_left,Nat.mod_eq_of_lt (by unfold span;omega)]
    simp
  rw [g.observation r a k h _ (bounds _ _).1,g.observation r a k h _ (bounds _ _).2.1,
    (inputs _ _ _).1,(inputs _ _ _).2,((g.reset r).contacts k 3).1,reading,z,y,f]
  exact ⟨rfl,rfl,rfl⟩

end Rule30.ForwardLoom.Bobbin
