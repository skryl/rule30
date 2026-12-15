import Rule30.ForwardLoomPivot

/-! The complete prefix writes count(n,i) V tokens. The block
with index j contributes the U tokens. Equality puts their counts
on the drainage boundary. Strict inequality gives the live invariant. -/
namespace Rule30.ForwardLoom.Pivot
open Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path (state live plus)
open Spark.Source (group tape join cfg program pop popStep popSmall Stops)
open Cadence (pad)

def widthV (n i j : Nat) := 3*level n i-boundary n j
def payload (n i j : Nat) := tape (boundary n j) (widthV n i j)

variable (n : Nat) {i j : Nat} {s : Bits}

theorem ascending (b : j<i) : 2*2^j≤2^i := by
  rw [←Nat.pow_succ']
  exact Nat.pow_le_pow_right (by decide) b

theorem digits (l : i≤n) : pop (level n i)=2 := by
  induction n generalizing i with
  | zero => rw [show i=0 by omega,show level 0 0=9 by decide,pop,pop,pop,pop,pop]
  | succ n ih =>
    cases i with
    | zero =>
      have h (k : Nat) : pop (8*scale k)=1 := by
        induction k with
        | zero => rw [show 8*scale 0=8 by decide,pop,pop,pop,pop,pop]
        | succ k a =>
          rw [popStep,show 8*scale (k+1)=2*(8*scale k) by unfold scale;rw [Nat.pow_succ];omega]
          rw [show 2*(8*scale k)/2=8*scale k by omega,a];omega
      rw [popStep,show level (n+1) 0=2*(8*scale n)+1 by
        unfold level scale;rw [Nat.pow_succ];omega,
        show (2*(8*scale n)+1)/2=8*scale n by omega,h];omega
    | succ i =>
      rw [popStep,show level (n+1) (i+1)=2*level n i by
        unfold level scale;rw [Nat.pow_succ,Nat.pow_succ];omega,
        show 2*level n i/2=level n i by omega,ih (by omega)];omega

theorem produced (h : valid n i s) (l : i≤n) (b : j≤i) :
    tail n i j++group false s.length=payload n i j := by
  rw [tail,core,endRun,payload,tape,tape,List.append_assoc,List.append_assoc,←join,←join,h]
  have a := le n l
  have d := le n (Nat.le_trans b l)
  congr 2
  unfold count widthV boundary level;omega

theorem loaded (h : valid n i s) (l : i≤n) (b : j≤i) :
    state program (input n i j s) (span n i)=CTS.initial program (payload n i j) := by
  change Spark.Source.atStep (cfg 0 (pad (flags s)++tail n i j)) (span n i)=_
  rw [show span n i=4*(flags s).length by rw [flags,List.length_map,h,span],Cadence.pass,
    written,produced n h l b];rfl

theorem rest (h : valid n i s) (l : i≤n) (b : j≤i) (d : Nat) :
    state program (input n i j s) (span n i+d)=state program (payload n i j) d := by
  rw [state,plus]
  exact congrArg (fun x => iterateSource CTS.next x d) (loaded n h l b)

theorem safe (l : i≤n) (b : j<i) :
    Spark.Source.Safe 0 (boundary n j) (widthV n i j) := by
  have a := le n l
  have d := ascending b
  have e := Nat.two_pow_pos j
  unfold Spark.Source.Safe widthV boundary level;omega

theorem prior (h : valid n i s) (l : i≤n) (b : j≤i) :
    live program (input n i j s) (span n i) := by
  intro d u
  apply Spark.Source.before
  change d<(input n i j s).length
  rw [lengthIn n h l (Nat.le_trans b l)]
  unfold span count at u
  unfold size;omega

theorem permanent (h : valid n i s) (l : i≤n) (b : j<i) (d : Nat) :
    ¬CTS.halted (state program (input n i j s) d) := by
  by_cases q : d<span n i
  · exact prior n h l (Nat.le_of_lt b) d q
  rw [show d=span n i+(d-span n i) by omega,rest n h l (Nat.le_of_lt b)]
  exact Spark.Source.infinite 0 _ _ _ (safe n l b)

theorem duration (l : i≤n) :
    index n=span n i+Spark.Source.time (level n i) 0 := by
  have a := le n l
  have d := pos n
  rw [Spark.Source.time,digits n l]
  unfold span count index level;omega

theorem bank (i : Nat) : CTS.initial program (payload n i i)=Spark.Source.bank (level n i) 0 := by
  change cfg 0 (payload n i i)=_
  rw [payload,Spark.Source.bank,show widthV n i i=level n i by unfold widthV boundary;omega,
    boundary,Nat.add_zero]

theorem first (h : valid n i s) (l : i≤n) : Stops (CTS.initial program (full n i s)) (index n) := by
  have w := Spark.Source.drains (level n i) 0 (by decide)
  rw [←bank] at w
  rw [duration n l]
  constructor
  · change CTS.halted (state program (input n i i s) (span n i+_))
    rw [rest n h l (Nat.le_refl _)]
    exact w.1
  intro d u
  by_cases q : d<span n i
  · exact prior n h l (Nat.le_refl _) d q
  change ¬CTS.halted (state program (input n i i s) d)
  rw [show d=span n i+(d-span n i) by omega,rest n h l (Nat.le_refl _)]
  exact w.2 _ (by omega)

theorem earlier (h : valid n i s) (l : i≤n) (b : j≤i) :
    live program (input n i j s) (index n) := by
  rcases Nat.lt_or_eq_of_le b with g|rfl
  · exact fun d _ => permanent n h l g d
  exact (first n h l).2

theorem classification (h : valid n i s) (l : i≤n) (b : j≤i) :
    Spark.Source.stops (input n i j s) ↔ j=i := by
  rcases Nat.lt_or_eq_of_le b with g|rfl
  · exact iff_of_false (fun ⟨d,a⟩ => permanent n h l g d a) (Nat.ne_of_lt g)
  exact iff_of_true ⟨_,(first n h l).1⟩ rfl

end Rule30.ForwardLoom.Pivot
