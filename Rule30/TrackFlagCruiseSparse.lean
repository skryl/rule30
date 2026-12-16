import Rule30.TrackFlagCruiseLag

/-! Different ramps have at least one blank tick between them.
Only a single intended ramp can affect any pair of consecutive views. -/
namespace Rule30.TrackFlag.Glide.Cruise
open Rotor.Front.Pair.Compass
open Queue (panel)
open TrackPairRead
open TrackPairRead.Serial
open Raw (gap slotAt drop half margin window code depth)
set_option Elab.async false
set_option maxHeartbeats 2400000

variable {p : CTS.Program} {e s d r k t : Nat}

theorem clearance (p : CTS.Program) (e : Nat) : 2*(gap p+e+3)≤half p e := by
  have a := Nat.mul_le_mul_left (P p) (square e)
  have b := Nat.mul_le_mul_right e (wide p)
  have c := margin p
  have g : 4≤gap p := Nat.le_add_left ..
  unfold half
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm _ 2] at a
  omega

theorem separated (h : Event p e s d) (g : Event p e r k)
    (y : s≤r+2*(gap p+e+1)+3) (z : r≤s+2*(gap p+e+1)+3) : s=r := by
  have a := clearance p e
  rcases window h with u|u|u <;> rcases window g with v|v|v <;>
    first | omega | exact (code h).symm.trans (by rw [show drop p s=drop p r by omega,code g])

theorem adjacent (h : Event p e s d) (u : 0<pulse p s d (t+1)) :
    lag p (t+1)=pulse p s d (t+1) ∧ lag p t=pulse p s d t := by
  have m := h.distance
  have y := reach u
  constructor
  · have w := below h (t+1)
    obtain ⟨r,k,g,f⟩ := witness (show 0<lag p (t+1) by omega)
    rw [(covered h u).1] at g
    have l := g.distance
    have z := reach (p:=p) (s:=r) (d:=k) (t:=t+1) (by omega)
    have b := separated h g (by omega) (by omega)
    subst r
    rwa [←depth h g] at f
  have w := below h t
  by_cases v : 0<lag p t
  · obtain ⟨r,k,g,f⟩ := witness v
    have a : 0<pulse p r k t := by omega
    have b := (covered g a).2
    rw [(covered h u).1] at b
    rw [←b] at g
    have l := g.distance
    have z := reach a
    have d' := separated h g (by omega) (by omega)
    subst r
    rwa [←depth h g] at f
  omega

theorem age (h : Event p e s d) : 4≤s := by
  have a := h.room.1
  have b := Nat.le_mul_of_pos_right (P p)
    (show 0<start e from Nat.mul_pos (Nat.pow_pos (by decide)) (by decide))
  have := wide p
  omega

theorem close (h : Event p e s d) (l : t≤s) (a : s≤t+3) :
    lag p t=pulse p s d t := by
  have f := age h
  have g : 4≤gap p := Nat.le_add_left ..
  have b : 0<pulse p s d t := by
    simp only [pulse]
    repeat' split
    all_goals omega
  have y := adjacent (t:=t-1) h (by rwa [Nat.sub_add_cancel (by omega : 1≤t)])
  rw [Nat.sub_add_cancel (by omega : 1≤t)] at y
  exact y.1

def velocity (p : CTS.Program) (t : Nat) := path p t-path p (t-1)

theorem location (h : Event p e s d) :
    path p s=(panel p).source+↑s-↑d := by
  rw [path,close h (by omega) (by omega)]
  have q : (panel p).source=(-2:Int) := rfl
  simp [pulse,Queue.stop,Raw.gap,q]
  omega

theorem arrived (h : Event p e s d) :
    velocity p s=1 ∧
    velocity p (s-1)=(if drop p s=2 then 2 else 0) ∧
    velocity p (s-2)=(if drop p s=3 ∨ drop p s=2 then 0 else 2) := by
  have f := age h
  have g : 4≤gap p := Nat.le_add_left ..
  simp only [velocity,path,Nat.sub_sub,show 1+1=2 from rfl,show 2+1=3 from rfl,
    close h (Nat.le_refl s) (by omega),close h (Nat.sub_le s 1) (by omega),
    close h (Nat.sub_le s 2) (by omega),close h (Nat.sub_le s 3) (by omega)]
  simp only [pulse,Nat.le_refl,if_true,show ¬s≤s-1 by omega,show ¬s≤s-2 by omega,
    show ¬s≤s-3 by omega,show s-1+1=s by omega,show s-2+2=s by omega,
    show s-(2:Nat)+1=s-1 by omega,show s-3+1=s-2 by omega,show s-3+2=s-1 by omega,
    show ¬s=s-1 by omega,show ¬s=s-2 by omega,if_false]
  repeat' split
  all_goals omega

end Rule30.TrackFlag.Glide.Cruise
