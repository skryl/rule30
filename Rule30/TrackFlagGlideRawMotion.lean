import Rule30.TrackFlagGlideRawSparse

/-! The site is stationary on approach, then takes one coded step
and departs at velocity two. Motion at velocity one between ramps
is on a permanently blank ray. -/
namespace Rule30.TrackFlag.Glide.Raw
open Rotor.Front.Pair.Compass
open TrackPairRead
open Pulse (Word)
set_option Elab.async false
set_option maxHeartbeats 2100000

variable {p : CTS.Program} {t s e d : Nat}

theorem transit (h : ¬∃e d,Event p e (t+1) d) :
    (lag p (t+1)=0 ∧ lag p t≤1) ∨
    lag p (t+1)=lag p t+1 ∨ lag p t=lag p (t+1)+1 := by
  by_cases g : 0<lag p (t+1)
  · obtain ⟨s,d,f,m⟩ := witness g
    have u : s≠t+1 := by rintro rfl;exact h ⟨_,_,f⟩
    have a := adjacent (t:=t) f (by omega)
    rw [a.1,a.2]
    unfold pulse at *
    by_cases l : t+1<s
    · simp only [if_pos l,if_pos (show t<s by omega)] at a ⊢
      omega
    simp only [if_neg l,if_neg (show ¬t<s by omega)] at a ⊢
    omega
  left
  have y : lag p (t+1)=0 := by omega
  refine ⟨y,?_⟩
  by_cases l : 0<lag p t
  · obtain ⟨s,d,f,m⟩ := witness l
    have u : s≠t+1 := by rintro rfl;exact h ⟨_,_,f⟩
    have b := below f (t+1)
    unfold pulse at b m
    split at b <;> split at m <;> omega
  omega

def velocity (p : CTS.Program) (t : Nat) : Int := path p t-path p (t-1)

theorem ordinary (h : ¬∃e d,Event p e (t+1) d) :
    (lag p (t+1)=0 ∧ velocity p (t+1)=1) ∨
    velocity p (t+1)=0 ∨ velocity p (t+1)=2 := by
  have m := transit h
  rw [velocity,Nat.add_sub_cancel,path,path]
  omega

theorem stepAt (h : Event p e s d) : velocity p s=1-↑(drop p s) := by
  rw [velocity,(location h).2]
  omega

theorem speed (p : CTS.Program) (t : Nat) :
    -2≤path p (t+1)-path p t ∧ path p (t+1)-path p t≤2 := by
  by_cases z : ∃e d,Event p e (t+1) d
  · obtain ⟨e,d,g⟩ := z
    have r := stepAt g
    have := less p (t+1)
    rw [velocity,Nat.add_sub_cancel] at r
    omega
  have m := ordinary z
  rw [velocity,Nat.add_sub_cancel] at m
  omega

theorem bounded (p : CTS.Program) (t : Nat) (l : 0<t) :
    velocity p t∈[(-2:Int),-1,0,1,2] := by
  have e := speed p (t-1)
  rw [Nat.sub_add_cancel l] at e
  simp only [velocity,List.mem_cons,List.not_mem_nil,or_false]
  omega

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

end Rule30.TrackFlag.Glide.Raw
