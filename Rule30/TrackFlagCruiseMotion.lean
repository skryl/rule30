import Rule30.TrackFlagCruiseSparse

/-! The site is stationary on approach, then takes three coded steps
and departs at velocity two. Motion at velocity one between ramps
is on a permanently blank ray. -/
namespace Rule30.TrackFlag.Glide.Cruise
open Rotor.Front.Pair.Compass
open TrackPairRead
open Raw (gap slotAt margin)
open Pulse (Word)
set_option Elab.async false
set_option maxHeartbeats 2100000

variable {p : CTS.Program} {t s e d : Nat}

theorem slope (a : s≠t+1) :
    (pulse p s d (t+1)=0 ∧ pulse p s d t≤1) ∨
    pulse p s d (t+1)=pulse p s d t+1 ∨
    pulse p s d t=pulse p s d (t+1)+1 := by
  have g : 4≤gap p := Nat.le_add_left ..
  simp only [pulse]
  repeat' split
  all_goals omega

theorem transit (h : ¬∃e d,Event p e (t+1) d) :
    (lag p (t+1)=0 ∧ lag p t≤1) ∨
    lag p (t+1)=lag p t+1 ∨ lag p t=lag p (t+1)+1 := by
  by_cases g : 0<lag p (t+1)
  · obtain ⟨s,d,f,m⟩ := witness g
    have u : s≠t+1 := by rintro rfl;exact h ⟨_,_,f⟩
    have a := adjacent (t:=t) f (by omega)
    rw [a.1,a.2]
    exact slope u
  left
  have y : lag p (t+1)=0 := by omega
  refine ⟨y,?_⟩
  by_cases l : 0<lag p t
  · obtain ⟨s,d,f,m⟩ := witness l
    have u : s≠t+1 := by rintro rfl;exact h ⟨_,_,f⟩
    have b := below f (t+1)
    have a := slope (p:=p) (d:=d) u
    omega
  omega

theorem ordinary (h : ¬∃e d,Event p e (t+1) d) :
    (lag p (t+1)=0 ∧ velocity p (t+1)=1) ∨
    velocity p (t+1)=0 ∨ velocity p (t+1)=2 := by
  have m := transit h
  rw [velocity,Nat.add_sub_cancel,path,path]
  omega

theorem speed (p : CTS.Program) (t : Nat) :
    0≤path p (t+1)-path p t ∧ path p (t+1)-path p t≤2 := by
  by_cases z : ∃e d,Event p e (t+1) d
  · obtain ⟨e,d,g⟩ := z
    have r := (arrived g).1
    rw [velocity,Nat.add_sub_cancel] at r
    omega
  have m := ordinary z
  rw [velocity,Nat.add_sub_cancel] at m
  omega

theorem bounded (p : CTS.Program) (t : Nat) (l : 0<t) :
    0≤velocity p t ∧ velocity p t≤2 := by
  have e := speed p (t-1)
  rw [Nat.sub_add_cancel l] at e
  exact e

theorem blank (w : Word) (h : lag p t=0) :
    run ((Queue.code p).row w) t (path p t)=false := by
  rw [path,h,Int.natCast_zero,Int.sub_zero]
  exact Four.edge p w false t

theorem startBlank (p : CTS.Program) (w : Word) :
    run ((Queue.code p).row w) 0 (path p 0)=false := by
  apply blank
  by_cases h : 0<lag p 0
  · obtain ⟨s,d,f,m⟩ := witness h
    have v := reach (m ▸ h : 0<pulse p s d 0)
    have u := f.room.1
    have k : 0<Serial.start (slotAt p 0) := Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)
    have a := Nat.le_mul_of_pos_right (P p) k
    have b := margin p
    omega
  omega

end Rule30.TrackFlag.Glide.Cruise
