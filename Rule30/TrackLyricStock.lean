import Rule30.TrackLyricFilm

namespace Rule30.TrackLyric
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open HiddenTile.Ivy.Fifo (Word line config)
open ForwardLoom.B75
open Meter (Schedule good)
open TrackDuet (Film Dates blockTime Ongoing)
set_option Elab.async false
set_option maxHeartbeats 550000

variable {x : Row} {Y : Lane} {s t : Nat}

theorem alignedInput (v : Proper Y) (g : receive Y t=true) : t%blockTime=19 := by
  simp only [receive,List.any_eq_true,List.mem_range,issued] at g
  obtain ⟨k,_,i,h,e⟩ := g
  obtain ⟨b,w⟩ := (inside v h).2.2
  unfold blockTime at *;omega

theorem idle (g : receive Y t=false) :
    movie x Y (t+1)=Rule30.step (movie x Y t) := by simp [movie,g]

theorem passage (x : Row) (l : ∀t,s≤t → t<s+n → receive Y t=false) :
    movie x Y (s+n)=run (movie x Y s) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [←Nat.add_assoc,idle (l _ (by omega) (by omega)),ih (fun t a b => l t a (by omega))]
    rfl

theorem prelude19 (x : Row) (v : Proper Y) (h : blockTime∣s) :
    movie x Y (s+19)=run (movie x Y s) 19 := by
  apply passage
  intro t a b
  rw [Bool.eq_false_iff]
  intro y
  have d := alignedInput v y
  obtain ⟨w,r⟩ := h
  unfold blockTime at *;omega

theorem block (x : Row) (v : Proper Y) (h : blockTime∣s) {m} (g : Strike.Base (movie x Y s) m) :
    movie x Y (s+blockTime)=run
      (Strike.pin (movie x Y (s+19)) (receive Y (s+19))) 524269 := by
  rw [show s+blockTime=s+19+1+524268 by unfold blockTime;omega]
  have l : ∀t,s+19+1≤t → t<s+19+1+524268 → receive Y t=false := by
    intro t a b
    rw [Bool.eq_false_iff]
    intro y
    have d := alignedInput v y
    obtain ⟨w,r⟩ := h
    unfold blockTime at *;omega
  rw [passage _ l,movie]
  cases z : receive Y (s+19)
  · have a := Strike.Contact.quiet g.contact
    rw [←prelude19 _ v h] at a
    rw [a,show 524269=1+524268 by decide,run_add]
    rfl
  rw [show 524269=1+524268 by decide,run_add]
  rfl

theorem ready (g : Strike.Base x 0) (v : Proper Y) (a : blockTime∣t) :
    ∃m,Strike.Base (movie x Y t) m := by
  obtain ⟨n,rfl⟩ := a
  induction n with
  | zero => rw [Nat.mul_zero,movie];exact ⟨_,g⟩
  | succ n ih =>
    obtain ⟨m,y⟩ := ih
    have h := Nat.dvd_mul_right blockTime n
    rw [Nat.mul_succ,block _ v h y,prelude19 _ v h]
    exact ⟨_,(y.contact.exec _).2⟩

theorem single (v : Proper Y) (g : Strike.Base x 0) (a : receive Y t=true) :
    movie x Y t (-8)=false ∧ Strike.pin (movie x Y t) true (-8)=true ∧
      ∀j,j≠ -8 → Strike.pin (movie x Y t) true j=movie x Y t j := by
  have h := alignedInput v a
  have s : blockTime∣t-19 := by
    refine ⟨t/blockTime,?_⟩
    unfold blockTime at *;omega
  obtain ⟨_,r⟩ := ready g v s
  have y := Strike.Contact.native r.contact
  rw [←prelude19 _ v s,show t-19+19=t by unfold blockTime at h;omega] at y
  exact ⟨y,rfl,fun _ b => if_neg b⟩

end Rule30.TrackLyric
