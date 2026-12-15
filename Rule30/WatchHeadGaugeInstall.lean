import Rule30.WatchHeadGaugeFirst

/-! A fixed final zero-output instruction sends an unexhausted pulse
into a permanently escaping orbit. The input data, including this
one instruction, use the existing fixed period-3495 and zero tails. -/
namespace Rule30.HeadGauge
open Packet Plan.Packed Ruler HeadChip

def park : Job := ⟨0,false⟩

def close (us : Program) : Program := us++[park]

def machine (f : List Bool → Program) (b : List Bool → Bool) :=
  install (fun w => close (f w)) b

def Eventually (x : Row) (t : Nat) := ∃ k,lit (frame x k) (t+k)

variable {x : Row} {j z : Int} {q : Bool} {t : Nat} {us : Program}

theorem parked (q : Bool) : park.act q=false := by cases q <;> decide +kernel

theorem faster (j : Int) (t : Nat) :
    height (j-233) (t+173)=height j t+18069 := by unfold height;omega

theorem escaped (h : Live x j false blank) (p : 9457≤height j t) (k : Nat) :
    ¬lit (frame x k) (t+k) := by
  induction k using Nat.strongRecOn generalizing x j t with
  | ind k ih =>
    by_cases b : k<173
    · exact shadow h p k b
    have a : Live (frame x 173) (j-233) false blank := h.step
    rw [show k=173+(k-173) by omega,add,←Nat.add_assoc]
    exact ih (k-173) (by omega) a (by rw [faster];omega)

theorem Valid.escapes (v : Valid us z q) (h : Carries x j t q z (load (close us) blank)) :
    ¬Eventually x t := by
  rw [close,load_append] at h
  have a := v.quiet h
  have e := h.advance us
  rw [load,load] at e
  have b := e.wait park v.finish
  have c := e.next park
  rw [parked] at b c
  have k := quietJoin a b
  rintro ⟨r,m⟩
  by_cases l : r<elapsed q us+cost false
  · exact k _ l m
  have g : 9457≤height (j-962*↑us.length-962) (t+elapsed q us+cost false) := by
    rw [c.2]
    have := v.finish
    simp [update]
    omega
  apply escaped c.1 g (r-(elapsed q us+cost false))
  rw [←add,←add,←Nat.add_assoc (elapsed q us),Nat.add_assoc t,Nat.add_assoc t,show elapsed q us+cost false+
    (r-(elapsed q us+cost false))=r by omega]
  exact m

theorem exhaust (l : 0<z) (h : Carries x j t q z (load (close us) blank)) :
    Eventually x t ↔ EmptyAt us z q := by
  rcases casesOf us q l with v | ⟨a,u,b,e,g⟩
  · exact iff_of_false (v.escapes h) v.safe
  rw [e,close,List.append_assoc,List.cons_append] at h
  rw [e]
  exact iff_of_true ⟨_,(g.first h).2⟩ (g.empty b)

theorem start (f : List Bool → Program) (b : List Bool → Bool) (w : List Bool) :
    Carries ((machine f b).row w) 0 0 (b w) 1 (load (close (f w)) blank) :=
  ⟨active _ _ w,originHeight⟩

theorem correct (f : List Bool → Program) (b : List Bool → Bool) (w : List Bool) :
    (∃ t,lamp ((machine f b).row w) t) ↔ EmptyAt (f w) 1 (b w) := by
  simpa only [Eventually,Nat.zero_add,physical] using exhaust (by decide) (start f b w)

theorem first (f : List Bool → Program) (b : List Bool → Bool) (w : List Bool)
    (a : Program) (u : Job) (v : Program) (e : f w=a++u::v)
    (r : Last a u 1 (b w)) :
    let k := elapsed (b w) a+668
    lamp ((machine f b).row w) k ∧ ∀ d<k,¬lamp ((machine f b).row w) d := by
  have h := start f b w
  rw [e,close,List.append_assoc,List.cons_append] at h
  exact (r.first h).physical

end Rule30.HeadGauge
