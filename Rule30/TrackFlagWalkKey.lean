import Rule30.TrackFlagWalkLens

/-! Two positively identified pauses, two ticks apart, suffice to
identify the exact opening three ticks later. At a winning trial,
the earlier two light cones force both tests to succeed. -/
namespace Rule30.TrackFlag.Walk
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Ruler (frame)
open Glide (Starts)
set_option Elab.async false
set_option maxHeartbeats 2300000

def key (p : CTS.Program) (x : Row) (t : Nat) := seen p x (t-5) && seen p x (t-3)

variable {p : CTS.Program} {t e : Nat} {x : Row} {w : Word}

theorem licensed (h : key p x t=true) : ∃e,valid p e ∧ t=date p e := by
  rw [key,Bool.and_eq_true] at h
  obtain ⟨a,b⟩ := sound h.1
  obtain ⟨c,d⟩ := sound h.2
  have z : pattern p (t-3) := by rw [pattern,Nat.sub_sub];exact ⟨b,d⟩
  have f := genuine z c
  exact ⟨_,f.1,by omega⟩

theorem cell (l : date p e-3≤t) (u : t<finish p e) (x : Row) (i : Int) :
    view p x t i=frame x t (ray e+i) := by
  rw [view,frame,cruising l u,show ray e+↑t+i=ray e+i+↑t by omega]

theorem firstSite (g : valid p e) :
    path p (date p e-5)=ray e+1+↑(date p e-5:Nat) := by
  have a := age p e
  have l : date p e≤finish p e := Nat.le_add_right ..
  have y := inside (p:=p) (e:=e) (t:=date p e-5) (by omega) (by omega)
  rw [path,level,y,amount,first,if_pos g,if_pos (by omega),if_neg (by omega)]
  unfold ray depth duration
  omega

theorem unlock (a : Starts p) (g : valid p e) (h : wins p w e) :
    key p ((Queue.code p).row w) (date p e)=true := by
  have y := age p e
  have k : 0<e := Nat.lt_of_le_of_lt (Nat.zero_le _) (scale g)
  obtain ⟨v,u⟩ := arranged g
  rw [Nat.sub_sub,show 3+2=5 from rfl] at v
  rw [key,Bool.and_eq_true,incoming (by omega) (firstSite g) v,
    incoming (by omega) (cruising (Nat.le_refl _) (by unfold finish duration;omega)) u]
  constructor
  · apply cone4
    intro j l
    rw [bit,show date p e-5-1+4=date p e-2 by omega]
    apply filled a g h _ (by omega)
    unfold ray depth duration
    omega
  apply cone2
  intro j l
  rw [bit,show date p e-3-1+2=date p e-2 by omega]
  apply filled a g h _ (by omega)
  unfold ray depth duration
  omega

end Rule30.TrackFlag.Walk
