import Rule30.WatchHeadCascadeGate

/-!
Five rays below the writer need a finite check, because the
comparison can reach no farther in eleven ticks. The check proves
that the next receiver is independent of the comparison. Rewinding
the lower input can use the same word on every branch.
-/
namespace Rule30.HeadCascade
open HeadCompare (near change)
open Packet (Has evolve agree)
open Plan.Packed (join)
open Preload (Before rewind)

def shieldWord (x : Bool) (low high : Nat) :=
  join 1 5 low (join 1 17 (near x false true) high)

set_option maxHeartbeats 5000000 in
private theorem shield : ∀ x : Bool, ∀ low high : Fin 32,
    agree 5 (evolve (shieldWord x low.val high.val) 11)
      (evolve (shieldWord x low.val 0) 11)=true := by
  decide +kernel

variable {v w : Row} {j : Int} {x r : Bool}

private theorem ends {low : Fin 32} (h : Has v j 17 (near x false true))
    (a : Has v (j-5) 5 low.val) :
    Has (run v 11) (j+6) 5 (evolve (shieldWord x low.val 0) 11) := by
  obtain ⟨u,g⟩ := extra v (j+↑(17:Nat)) 5
  have y := h.append g
  rw [←show j-5+↑(5:Nat)=j by omega] at y
  have t := ((a.append y).after 11 (m:=5) (by decide)).replace
    (Nat.le_refl _) (shield x low u)
  rwa [show j-5+↑(11:Nat)=j+6 by omega] at t

theorem protect (h : Has v j 17 (near x false true))
    (g : Has w j 17 (near x false true)) (eq : ∀ i<j, v i=w i)
    (i : Int) (hi : i<j+11) : run v 11 i=run w 11 i := by
  by_cases k : i<j+6
  · apply light_cone
    intro a _ b
    by_cases d : a<j
    · exact eq _ d
    have c := (h (a-j).toNat (by omega)).symm.trans (g _ (by omega))
    rwa [show j+↑(a-j).toNat=a by omega] at c
  obtain ⟨u,p⟩ := extra v (j-5) 5
  have y : Has w (j-5) 5 u.val := by
    intro n hn
    rw [p _ hn,eq _ (by omega)]
  have z := (ends h p (i-(j+6)).toNat (by omega)).symm.trans (ends g y _ (by omega))
  rwa [show j+6+↑(i-(j+6)).toNat=i by omega] at z

theorem Gate.same (h : Gate v j x r) (p : Bool) (i : Int) (hi : i<j+11) :
    run (change v j p) 11 i=run v 11 i := by
  apply protect (h.switch p).prefix h.prefix _ i hi
  intro b hb
  rw [change,HeadSplit.put,if_neg (by omega)]

theorem wind {n t word : Nat} {f : Preload.Bits}
    (h : Before v j n (rewind word t f)) (p : Has v j (2*t) word) :
    Before (run v t) (j+↑t) n f := by
  induction t generalizing f with
  | zero => simpa [run,rewind] using h
  | succ t ih =>
    rw [rewind] at h
    have a : Has v j (2*t) word := fun i hi => p i (by omega)
    rw [run,show j+↑(t+1)=j+↑t+1 by omega]
    exact (ih h a).next (p.after t (by omega))

theorem Gate.preload {n : Nat} {f : Preload.Bits} (h : Gate v j x r)
    (b : Before v j n (rewind (near x false true) 11 f)) :
    Before (run v 11) (j+11) n f := by
  let w : Row := fun i =>
    if i<j then v i else (near x false true).testBit (i-j).toNat
  have up (n : Nat) : Has w j n (near x false true) := by
    intro i _
    rw [show w (j+↑i)=(near x false true).testBit (j+↑i-j).toNat by
      unfold w;rw [if_neg (by omega)],show (j+↑i-j).toNat=i by omega]
  have lo (i : Int) (hi : i<j) : v i=w i := by simp [w,hi]
  have a : Before w j n (rewind (near x false true) 11 f) := by
    intro i hi
    rw [←lo _ (by omega),b i hi]
  have t := wind a (up _)
  intro i hi
  rw [protect h.prefix (up 17) lo _ (by omega)]
  exact t i hi

end Rule30.HeadCascade
