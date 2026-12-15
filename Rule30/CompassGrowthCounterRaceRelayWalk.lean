import Rule30.CompassGrowthCounterRaceRelayCode

/-!
The two blind walkers from Chase are used with an immediate
start. The first physical credit sends the scout outward.
Later credits leave it alone. On the first X debit, the scout
has a lead of eleven ticks per credit. It meets the courier
after five ticks per unit, then both return in six more.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Relay
open Cancel.Feedback.Cascade.Division.Store.Sum
namespace Walk
open Chase

def hunt (q t : Nat) : Pair := ⟨scout (11*q+t),courier t⟩
def home (q t : Nat) : Pair := ⟨Chase.back (5*q) t,Chase.back (5*q) t⟩
def orbit (q t : Nat) :=
  if t≤5*q then hunt q t else home q (t-5*q)

variable {q t : Nat}

theorem apart (l : t<5*q) : (hunt q t).courier.place<(hunt q t).scout.place := by
  dsimp [hunt,scout,courier,ceil16]
  omega

theorem meet (q : Nat) :
    (hunt q (5*q)).courier.place=5*q ∧ (hunt q (5*q)).scout.place=5*q := by
  dsimp [hunt,scout,courier,ceil16]
  omega

theorem closer (l : t<5*q) : Chase.next (hunt q t)=hunt q (t+1) := by
  have h := Nat.ne_of_gt (apart l)
  rw [Chase.next]
  simp only [h,false_and,if_false]
  dsimp only [hunt]
  rw [Chase.east,←Nat.add_assoc];rfl

theorem turn (q : Nat) : Chase.next (hunt q (5*q))=home q 1 := by
  have h := meet q
  have g : (hunt q (5*q)).scout.place=(hunt q (5*q)).courier.place ∧
      (hunt q (5*q)).courier.mode=.pursuing := ⟨h.2.trans h.1.symm,rfl⟩
  simp only [Chase.next,g,if_true]
  dsimp only [hunt,courier,scout]
  have e : ceil16 (11*q+5*q)=5*q := h.2
  rw [e];rfl

theorem westward (q t : Nat) : Chase.next (home q t)=home q (t+1) := by
  have h : (home q t).courier.mode≠.pursuing := by unfold home Chase.back;intro h;cases h
  rw [Chase.next]
  simp only [h,and_false,if_false]
  simp only [home,Chase.west]

theorem cycle (q t : Nat) : Chase.next (orbit q t)=orbit q (t+1) := by
  unfold orbit
  by_cases e : t<5*q
  · rw [if_pos (by omega),if_pos (by omega),closer e]
  by_cases g : t=5*q
  · subst t
    rw [if_pos (by omega),if_neg (by omega),show 5*q+1-5*q=1 by omega,turn]
  rw [if_neg (by omega),if_neg (by omega),westward,show t+1-5*q=t-5*q+1 by omega]

theorem chase (q t : Nat) : runWalk (orbit q 0) t=orbit q t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [runWalk,ih,cycle]

theorem release (q : Nat) : Chase.launch (outbound (153+11*q))=orbit q 0 := by
  rw [orbit,if_pos (by omega),Chase.launch,if_pos ⟨rfl,rfl⟩,outbound,if_neg (by omega),Nat.add_sub_cancel_left]
  rfl

theorem observes (q t : Nat) : arrived (orbit q t)=decide (11*q≤t) := by
  unfold orbit
  split
  · dsimp [arrived,hunt,scout,ceil16];rw [decide_eq_decide];omega
  dsimp [arrived,home,Chase.back,floor6];rw [decide_eq_decide];omega

theorem docked (q : Nat) : Chase.clear (orbit q (11*q))=dock := by
  have h : (orbit q (11*q)).scout.place=0 := of_decide_eq_true
    ((observes q _).trans (decide_eq_true (Nat.le_refl _)))
  have g : (orbit q (11*q)).courier.place=0 := by
    unfold orbit
    split
    · dsimp [hunt,courier];omega
    dsimp [home,Chase.back,floor6];omega
  rw [Chase.clear,if_pos h,if_pos g]

theorem stride (q t d : Nat) : runWalk (orbit q t) d=orbit q (t+d) := by
  rw [←chase,←add,chase]


def kick (z : Chase.Pair) : Chase.Pair :=
  if z.scout.place=0 ∧ z.scout.mode=.idle then
    {z with scout := scout 0} else z

def drainAt (i : Nat) := if i=0 then dock else outbound (153+11*i-1)
def writeAt (i : Nat) := if i=0 then dock else outbound (153+11*i)
def readAt (q i : Nat) :=
  if i=0 then (if q=0 then dock else outbound (153+11*q))
  else orbit q (11*i)
def giveAt (q i : Nat) := orbit q (11*i+1)

variable {i q : Nat}


theorem writing (i : Nat) : runWalk (drainAt i) 1=writeAt i := by
  unfold drainAt writeAt
  split
  · exact Chase.quiet _
  rw [Chase.more,show 153+11*i-1+1=153+11*i by omega]

theorem credited (i : Nat) : runWalk (kick (writeAt i)) 10=drainAt (i+1) := by
  rw [drainAt,if_neg (by omega),show 153+11*(i+1)-1=153+11*i+10 by omega]
  rw [←Chase.more]
  by_cases e : i=0
  · subst i;rfl
  rw [writeAt,if_neg e,kick,if_neg]
  unfold outbound
  rw [if_neg (by omega)]
  intro h
  cases h.2

theorem prepared (y : Nat) : runWalk (drainAt y) 1=readAt y 0 := writing y

theorem sees (b : i≤q) : arrived (readAt q i)=decide (i=q) := by
  by_cases h : i=0
  · subst i
    rw [readAt,if_pos rfl]
    by_cases e : q=0
    · subst q;rfl
    rw [if_neg e,arrived,outbound,if_neg (by omega)]
    dsimp [scout,ceil16];rw [decide_eq_decide];omega
  rw [readAt,if_neg h,observes,decide_eq_decide]
  omega

theorem reset (q : Nat) : Chase.clear (readAt q q)=dock := by
  by_cases e : q=0
  · subst q;rfl
  rw [readAt,if_neg e,docked]

theorem paid (h : i<q) :
    runWalk (if i=0 then Chase.launch (readAt q i) else readAt q i) 1=giveAt q i := by
  by_cases b : i=0
  · subst i
    rw [if_pos rfl,readAt,if_pos rfl,if_neg (by omega),release,chase]
    rfl
  rw [if_neg b,readAt,if_neg b,stride,giveAt]

theorem giving (q i : Nat) : runWalk (giveAt q i) 10=readAt q (i+1) := by
  rw [giveAt,stride,readAt,if_neg (by omega),show 11*i+1+10=11*(i+1) by omega]


theorem bonus (i : Nat) : runWalk (kick (writeAt i)) 11=writeAt (i+1) := by
  rw [show 11=10+1 by decide,Chase.add,credited,writing]

theorem send (h : i<q) : runWalk (Chase.launch (readAt q i)) 1=giveAt q i := by
  have a := paid h
  by_cases b : i=0
  · rw [if_pos b] at a
    exact a
  rw [if_neg b] at a
  have u : (readAt q i).courier.mode≠.idle := by
    rw [readAt,if_neg b,orbit]
    split <;> intro l <;> cases l
  rw [Chase.launch,if_neg (fun x => u x.2)]
  exact a

end Walk

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Relay
