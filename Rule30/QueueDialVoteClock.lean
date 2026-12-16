import Rule30.QueueDialVoteContact

/-! Rewind one common time while preserving all three vote cells.
A strobe with odd extra multiplier places every generated head at
the upper contact. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Vote
open Tower.Sentry.Canal
open Tower.Sentry.Canal.Edge (source reference rewind restored)
open Latch (translate move)
open Ruler (frame)

def initial (m : Nat) (v : Bits) := rewind (stage m v) (roof m+2) (date m)
def address (m : Nat) := roof m-↑(date m)

variable (m : Nat) (v : Bits) (l : 127≤m)
include l

private theorem blank : ∀i>roof m+2,stage m v i=false := by
  intro i h
  obtain ⟨k,rfl⟩ : ∃k:Nat,i=roof m+↑k := ⟨(i-roof m).toNat,by omega⟩
  rw [crest m v l]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 5<2^3)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem arrive : run (initial m v) (date m)=stage m v :=
  (restored (blank m v l) (date m)).1

omit l in
private theorem finiteRewind {x : Row} {r : Int} (h : ∀i>r,x i=false) (t : Nat) :
    Tower.Sentry.Canal.Edge.Finite (rewind x r t) := by
  have q := (restored h t).2 0 (Nat.zero_le _)
  rw [run] at q
  exact ⟨_,q⟩

theorem header : Fast.Top (initial m v) (address m) 5 := by
  apply Tower.Sentry.Canal.Edge.recoverTop (x:=initial m v) (t:=date m)
    (finiteRewind (blank m v l) (date m))
  intro i
  rw [frame,arrive m v l,even _ (by unfold date;omega),
    show address m+↑i+↑(date m)=roof m+↑i by unfold address;omega,crest m v l]

theorem landing : Lower (run (initial m v) (date m)) (Latch.origin (date m) 0) 8 := by
  rw [arrive m v l]
  have h := Corridor.links (actual m v l).shore 10
  rw [show d m-41*↑(10:Nat)=Latch.origin (date m) 0 by
    unfold d count Latch.origin Latch.distance Tower.Sentry.Canal.site;omega] at h
  exact h.phase (by decide)

theorem west : Lower (initial m v) 0 0 := by
  have q := Latch.initial (landing m v l)
  rw [show Tower.Sentry.Canal.site 0=(0:Int) by rfl] at q
  exact q

theorem earlier (i : Nat) (h : i≤date m) :
    ¬Watched.alarm.fires (run (initial m v) i) := Latch.before (landing m v l) i h

def base (l : 127≤m) : Fast.Clock where
  x := initial m v
  d := address m
  P := 2
  E := 0
  B j := witness 0 (address m) (2^(1+j))
  H i h := (header m v l).returns (k:=0) (P:=2) (by decide) i (by omega)
  L j := by
    have q := (west m v l).changed (address m) (1+j)
    rw [Nat.pow_add] at q ⊢
    exact q

theorem mounted : Binary.Loaded (base m v l) machine := by
  have q : (List.ofFn fun i : Fin (Fast.raw machine).length =>
      (5:Nat).testBit i.val)=Fast.raw machine := by decide +kernel
  apply Eq.trans _ q
  unfold Binary.table
  apply congrArg List.ofFn
  funext i
  simp only [base]
  exact header m v l i.val

def clock (l : 127≤m) :=
  Shift.clock (base m v l) 0 0 (scale m v) (oddScale m v) (Binary.age 0 (tape m v))

theorem loaded : Binary.Loaded (clock m v l) machine :=
  Shift.loaded _ _ _ _ _ _ (mounted m v l)

theorem raw : (clock m v l).x=initial m v ∧
    (clock m v l).P*duration m v=date m := by
  simp only [clock,Shift.clock,base,Nat.mul_zero,run,Shift.scale,Nat.pow_zero,Nat.one_mul]
  exact ⟨True.intro,by rw [Nat.mul_assoc,common,date]⟩

omit l in
private theorem commute (x : Row) (u z : Nat) :
    run (frame x z) u=frame (run x u) z := by
  funext i
  rw [frame,←run_add]
  have a := congrFun (Ruler.add x z u).symm (i-↑u)
  rw [frame,Int.sub_add_cancel,frame,
      show i-↑u+↑(z+u:Nat)=i+↑z by omega,Nat.add_comm z] at a
  exact a

private theorem prepared :
    Rightmost (frame (rest m) (2*2^j m)) (rest m) (d m+41) := by
  have a : Rightmost (frame source (2*2^j m)) source (reference.tap (j m)) := reference.change _
  have q := a.after (when m)
  rw [commute] at q
  have g := (aligned m l).1
  constructor
  · rw [rest,frame,move,translate,translate,
      show d m+41+↑(2*2^j m:Nat)-shift m=reference.tap (j m)+↑(when m)+↑(2*2^j m:Nat)
        by omega,show d m+41-shift m=reference.tap (j m)+↑(when m) by omega]
    exact q.1
  intro i h
  rw [rest,frame,move,translate,translate,
    show i+↑(2*2^j m:Nat)-shift m=i-shift m+↑(2*2^j m:Nat) by omega]
  exact q.2 _ (by omega)

private theorem shifted :
    Rightmost (frame (stage m v) (2*2^j m)) (stage m v) (d m+41) := by
  have a := prepared m l
  have q := upper m v
  constructor
  · by_cases h : stage m v (d m+41)=rest m (d m+41)
    · have u : ∀i≥d m+41,stage m v i=rest m i := by
        intro i g
        by_cases k : i=d m+41
        · rw [k,h]
        exact q _ (by omega)
      rw [Ruler.same u _ _ (by omega),h]
      exact a.1
    have y := (Ruler.front (show Rightmost (stage m v) (rest m) (d m+41) from ⟨h,q⟩)
      (2*2^j m)).1
    rw [Bool.eq_not_of_ne y,Bool.eq_not_of_ne h]
    exact fun e => a.1 (Bool.not_inj e)
  intro i hi
  rw [Ruler.same (a:=i) (fun z hz => q z (by omega)) _ _ (by omega),q i hi]
  exact a.2 i hi

theorem tapped :
    (clock m v l).tap (j m)+↑(date m)=d m+41 := by
  have h : Rightmost (frame (initial m v) (2*2^j m)) (initial m v)
      ((base m v l).tap (j m)) := (base m v l).change _
  have p := h.after (date m)
  rw [commute,arrive m v l] at p
  rw [clock,Shift.tap,Nat.zero_add,Nat.mul_zero,Int.natCast_zero,Int.add_zero]
  exact p.unique (shifted m v l)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Vote
