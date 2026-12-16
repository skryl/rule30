import Rule30.TrackChimeFrostFlightOnlineDecode

/-! A no-append walk begins at the current command. Its final triple
has absolute launch ages U, 2U, 3U, where U is the current tail
period. All decisions precede or coincide with the following step. -/
namespace Rule30.TrackChime.Frost.Flight.Online
open HiddenTile.Ivy.Fifo (Word)
open Divider (origin Wire Train)
set_option Elab.async false
set_option maxHeartbeats 500000

def period (i : Nat) (u : Word) := Drum.tail (unitAt i) u
def gapAt (i : Nat) (u : Word) := 2^(3*i+Snap.depth u.head?)

theorem tailStep (i : Nat) (d : Bool) (u : Word) :
    period (i+1) u=period i (d::u) := by
  rw [period,period,Drum.tail,Drum.tail,stretched,List.length_cons,Nat.pow_succ,Nat.mul_assoc]

theorem bare {w : Word} {i : Nat} {u : Word} {d : Bool} {n s : Nat}
    (g : At w i (d::u) n) (f : breaks (seed w) n s) :
    firstPass (seed w) n s (n+gapAt i (d::u)) ∧ At w (i+1) u (n+gapAt i (d::u)) := by
  obtain ⟨a,e,l⟩ := factor g
  constructor
  · rw [first g f,seed,movePass,←Nat.add_assoc,e,gapAt]
    exact returnAt _ _ l
  have h : HiddenTile.Ivy.Fifo.takeOne [] (d::u)=u := by
    cases d <;> simp [HiddenTile.Ivy.Fifo.takeOne]
  have a := Snap.oneStep (unitAt i) [] u d
  rw [h,show (if d=true then ([] : Word) else [])=[] by simp,
    Snap.pack,Nat.zero_mul,Nat.add_zero] at a
  rw [At,←Nat.add_assoc,g,stretched,a,gapAt,Nat.pow_add]
  rfl

theorem before (i : Nat) (a : Bool) (u : Word) :
    unitAt i+unitAt i≤gapAt i (a::u) := by
  rw [gapAt,Nat.pow_add,unitAt]
  cases a <;> simp [Snap.depth] <;> omega

inductive Walk (x : Row) : Mark → Nat → Nat → Nat → Nat → Prop
  | endAt {q n b c s} : Triple x q n b c s s → Walk x q n n b c
  | next {q n b c s r m t f g} : Triple x q n b c s r → s≠r → c≤m →
      firstPass x n s m → Walk x (revised s r) m t f g → Walk x q n t f g

def Ends (w : Word) (i : Nat) (u : Word) (t b c : Nat) :=
  age w+t=period i u ∧ b=t+period i u ∧ c=b+period i u

theorem walk {w : Word} {i : Nat} (u : Word) {n : Nat} (g : At w i u n) (t f a : Nat) :
    Walk (seed w) (marker i) n t f a ↔ Ends w i u t f a := by
  induction u generalizing i n with
  | nil =>
    have z : period i []=unitAt i := by simp [period,Drum.tail]
    have y : age w+n=unitAt i := by simpa [At,Snap.beginTime,Snap.pack] using g
    rw [Ends,z]
    constructor
    · intro h
      cases h with
      | endAt u =>
        have h := gap _ _ _ _ g u
        exact ⟨y,h.1,by omega⟩
      | next e l => exact (l (empty g e)).elim
    rintro ⟨v,rfl,rfl⟩
    have e : t=n := by omega
    subst t
    obtain ⟨_,_,_,_,h⟩ := meet _ _ _ _ g
    obtain ⟨rfl,rfl⟩ := gap _ _ _ _ g h
    have j := empty g h
    subst_vars
    exact .endAt h
  | cons d u ih =>
    have y (b c s r : Nat) (h : Triple (seed w) (marker i) n b c s r) : s≠r := by
      have z := decision g h
      intro e
      rw [compare,if_pos e] at z
      contradiction
    constructor
    · intro h
      cases h with
      | endAt u => exact (y _ _ _ _ u rfl).elim
      | next e _ _ p h =>
        have k := bare g e.first
        rw [update g e (by simp),uniquePass p k.1] at h
        have l := (ih k.2).mp h
        simpa only [Ends,tailStep i d u] using l
    intro z
    obtain ⟨b,c,s,r,h⟩ := meet _ _ _ _ g
    have k := bare g h.first
    have v := gap _ _ _ _ g h
    have := before i d u
    refine .next h (y _ _ _ _ h) (by omega : c≤n+gapAt i (d::u)) k.1 ?_
    rw [update g h (by simp)]
    exact (ih k.2).mpr (by simpa only [Ends,tailStep i d u] using z)

end Rule30.TrackChime.Frost.Flight.Online
