import Rule30.DoubleTapeCascadeSync

/-! Infinite zero extension on fixed periodic tails. A finite patch
depends on the operand but is independent of the observation horizon.
The same orbit has the correct base-four borrow at every depth. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade
open Ruler

def span (n : Nat) := 4288+4064*n

def stream (j : Int) : List Digit → Row
  | [] => profile j
  | d::ds =>
    aim (setDigit (profile j) j d) (stream (j-16) ds) (j-16) 8 (span (ds.length+1))

variable {x : Row} {j : Int} {d : Digit} {ds : List Digit}

theorem stream.outside (j : Int) (ds : List Digit) (i : Int) (low : i<syncBase j ds.length) :
    stream j ds i=profile j i := by
  cases ds with
  | nil => rfl
  | cons d ds =>
    rw [List.length_cons] at low
    unfold syncBase at low
    rw [stream,aim.outside _ _ _ _ _ _ (by unfold span;omega),setDigit,if_neg (by omega)]

theorem stream.first (j : Int) (d : Digit) (ds : List Digit) :
    Fits (stream j (d::ds)) (j-16) 16 (word d) := by
  intro i hi
  rw [stream,aim.outside _ _ _ _ _ _ (by omega),setDigit,if_pos (by omega),
    show (j-16+↑i-(j-16)).toNat=i by omega]

theorem stream.advance (j : Int) (d : Digit) (ds : List Digit) (i : Int) (hi : i<j-16) :
    frame (stream j (d::ds)) 8 i=stream (j-16) ds i := by
  let b := syncBase j (d::ds).length
  have inside (k : Int) (lo : b≤k) (h : k<j-16) :
      frame (stream j (d::ds)) 8 k=stream (j-16) ds k := by
    unfold b syncBase at lo
    rw [List.length_cons] at lo
    rw [stream,aim.correct _ _ _ _ _ _ (by unfold span;omega) h]
  by_cases lo : b≤i
  · exact inside i lo hi
  have early (k : Int) (hk : k<b+288) : k<syncBase (j-16) ds.length := by
    unfold b syncBase at hk
    rw [List.length_cons] at hk
    unfold syncBase
    omega
  have together : Agree (frame (stream j (d::ds)) 8) (frame (profile j) 8) b 288 := by
    intro k low high
    have a := early k high
    have h : k<j-16 := by unfold syncBase at a;omega
    rw [inside k low h,stream.outside _ _ _ a,profile.advance _ _ h]
  have back := synchronized together
  have all (k : Int) (bound : k<b+32) : stream j (d::ds) k=profile j k := by
    by_cases l : k<b
    · exact stream.outside _ _ _ l
    exact back k (by omega) bound
  have exactPrefix : frame (stream j (d::ds)) 8 i=frame (profile j) 8 i :=
    light_cone (fun k low high => all _ (by omega))
  rw [exactPrefix,profile.advance _ _ hi,stream.outside _ _ _ (early i (by omega))]

private theorem follow {p : Row} (eq : ∀ i<j, x i=p i) :
    ∀ i<j-16, frame x 8 i=frame p 8 i :=
  fun i hi => light_cone (fun k _ high => eq _ (by omega))

theorem profile.train (eq : ∀ i<j, x i=profile j i) (guard : x (j+1)=true) (m : Nat) :
    Train x j (List.replicate m 0) := by
  induction m generalizing x j with
  | zero => trivial
  | succ m ih =>
    rw [List.replicate_succ,Train]
    have s : Stage x (j-16) 0 := by
      refine ⟨?_,by rwa [show j-16+17=j+1 by omega]⟩
      intro i hi
      exact (eq _ (by omega)).trans (profile.word j i hi)
    exact ⟨s,ih (fun i hi => (follow eq i hi).trans (profile.advance j i hi)) s.run.2.2⟩

theorem stream.train (eq : ∀ i<j, x i=stream j ds i) (guard : x (j+1)=true) (m : Nat) :
    Train x j (ds ++ List.replicate m 0) := by
  induction ds generalizing x j with
  | nil => exact profile.train eq guard m
  | cons d ds ih =>
    rw [List.cons_append,Train]
    have s : Stage x (j-16) d := by
      refine ⟨?_,by rwa [show j-16+17=j+1 by omega]⟩
      intro i hi
      exact (eq _ (by omega)).trans (stream.first j d ds i hi)
    exact ⟨s,ih (fun i hi => (follow eq i hi).trans (stream.advance j d ds i hi)) s.run.2.2⟩

def infinite (b : Nat) (q : Bool) : Row := fun i =>
  if i<0 then stream 0 (digits b (width b)) i else if i=0 then q else decide (i=1)

theorem infinite.patch (b : Nat) (q : Bool) :
    (∀ i< (-4304:Int)-4064*(width b:Int), infinite b q i=key.testBit ((i+4304)%4064).toNat) ∧
    (∀ i>1, infinite b q i=false) ∧
    (∀ i≠0, infinite b q i=infinite b false i) ∧ infinite b q 0=q := by
  refine ⟨?_,?_,?_,by simp [infinite]⟩
  · intro i lo
    rw [infinite,if_pos (by omega),stream.outside _ _ _ (by
      unfold syncBase;rw [digits.length];omega),profile,Int.sub_zero,ether.periodic _ (by omega)]
  · intro i hi
    rw [infinite,if_neg (by omega),if_neg (by omega),decide_eq_false (by omega)]
  intro i ne
  simp only [infinite,if_neg ne]

private theorem sameValue (ds : List Digit) (m : Nat) :
    value (ds ++ List.replicate m 0)=value ds := by
  induction ds with
  | nil =>
    simp only [List.nil_append,value]
    induction m with
    | zero => rfl
    | succ m ih => rw [List.replicate_succ,value,ih];rfl
  | cons d ds ih => rw [List.cons_append,value,value,ih]

theorem infinite.train (b : Nat) (q : Bool) (m : Nat) :
    Train (infinite b q) 0 (digits b (width b) ++ List.replicate m 0) := by
  refine stream.train ?_ (by simp [infinite]) m
  exact fun _ hi => if_pos hi

theorem infinite.run (b : Nat) (q : Bool) (k : Nat) (lo : width b≤k) :
    let x := infinite b q
    opening x 0 k=b ∧
    Rule30.run x (8*k) (-8*k)=(q && decide (b=0)) ∧
    closing x 0 k+q.toNat=b+4^k*(Rule30.run x (8*k) (-8*k)).toNat := by
  have e := (infinite.train b q (k-width b)).correct
  rw [List.length_append,digits.length,List.length_replicate,Nat.add_sub_of_le lo,
    sameValue,digits.valueOf b _ (width.fits b),(infinite.patch b q).2.2.2,last,frame,
    show (0:Int)-16*k+↑(8*k:Nat)= -8*k by omega] at e
  exact e

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade
