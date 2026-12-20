import Rule30.TrackSpoolQuotientDelaySignal

/-!
A one-site test of the generated control after its second read. The
unchanged western suffix is enough for every later weight to retain
its ordinary effect. The canonical port time changes by exactly 3060*k
when a control bit of weight k changes.
-/
namespace Rule30.TrackSpool.Quotient.Delay
open HiddenFollow.Phase
open Bridge (Arrival)
open HiddenTile.Relay (put)
open Ruler (frame)

variable {x : Row} {j : Int} {p t r k : Nat} {b : Bool} {v : Code}

theorem Placed.wait (s : Placed x j p v) (h : Pulse x j p t) (l : r≤t) :
    Placed (frame x r) j (p+r) v := by
  induction v generalizing j p t with
  | nil => trivial
  | cons a v ih =>
    obtain ⟨k,b⟩ := a
    rw [Placed] at s ⊢
    have a : ∀i,i<r → Border (frame x i) j (p+i) :=
      fun i e => h.1 _ (by omega)
    have d := s.1.1.wait a
    have e := s.1.2.wait (t:=r) (q:=p+r+16) (fun i l =>
      (s.1.1.wait (t:=i) (fun n u => a _ (by omega))).exposed.rephase (by omega)) (by omega)
    rw [show p+r+phase k=p+phase k+r by omega]
    exact ⟨⟨d,e⟩,ih s.2 (advance h s.1) (by omega)⟩

def edit (x : Row) (j : Int) (t : Nat) (d : Bool) :=
  put (frame x (t+3247)) (j-4341) d

theorem ending (k : Nat) (b : Bool) :
    Tally.ending b (rail k)=period k b-3247+22 := by
  have h := (Tally.clock b (rail k)).2
  rw [rail,charge,List.length_replicate] at h
  rw [Tally.ending,rail]
  unfold period fast
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte] at h ⊢ <;> omega

theorem written (h : Pulse x j p t) (s : Slot x j p k b) (d : Bool) :
    Pulse (edit x j t d) (j-↑(space k)) (p+phase k+(t+3247)) (period k d-3247) := by
  have f := ((live h s).assign d).end
  rw [ending,show j-4860+519=j-4341 by omega,
    show j-4860-3789-12354*↑(rail k).length=j-↑(space k) by
      rw [rail,List.length_replicate];unfold space;omega,
    show 550+90*(rail k).length=550+4050*k by rw [rail,List.length_replicate];omega] at f
  have a := source h
  have e : (p+phase k+(t+3247))%34=(550+4050*k)%34 := by unfold phase;omega
  refine ⟨?_,f.2.1,by have := f.2.2;omega⟩
  intro i l
  exact (f.1 i l).rephase (by omega)

theorem changed (h : Pulse x j p t) (s : Placed x j p ((k,b)::v)) (d : Bool) :
    Pulse (edit x j t d) (j-↑(width ((k,b)::v))) (p+shift ((k,b)::v)+(t+3247))
      (cost ((k,d)::v)-3247) := by
  rw [Placed] at s
  have f := s.2.wait (r:=t+3247) (advance h s.1) (by unfold period fast;omega)
  have a : Placed (edit x j t d) (j-↑(space k)) (p+phase k+(t+3247)) v := by
    apply f.congr
    intro i l
    unfold space at l
    rw [edit,put,if_neg (by omega)]
  have z := onward (written h s.1 d) a
  rw [width,shift,cons,show j-↑(space k+width v:Nat)=j-↑(space k)-↑(width v) by omega,
    show p+(phase k+shift v)+(t+3247)=p+phase k+(t+3247)+shift v by omega,
    show period k d+cost v-3247=period k d-3247+cost v by unfold period fast;omega]
  exact z

theorem distinct (h : Pulse x j p t) (s : Slot x j p k b) (i : Int) :
    edit x j t (!b) i≠frame x (t+3247) i ↔ i=j-4341 := by
  rw [edit,put]
  by_cases a : i=j-4341
  · simp [a,raw h s]
  simp [a]

end Rule30.TrackSpool.Quotient.Delay
