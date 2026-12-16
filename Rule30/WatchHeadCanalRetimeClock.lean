import Rule30.WatchHeadCanalRetimeSource

/-! When contacts are confined to the actual line, the clock at
zero follows the same rhythm through the first spatial report. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Retime
open Meter.Thirteen.Link (bearing distance)
open Meter.Thirteen.Split

def patch (x : Row) (n : Nat) (G : Nat → Gate) (t : Nat) :=
  if t<155 then x else
    low x (station (inlet n) ((t-155)/129)-41) (port (G ((t-155)/129)) ((t-155)%129))

variable {x : Row} {G : Nat → Gate} {a u : Bool} {n t : Nat}

theorem roadStep (x : Row) (n : Nat) (G : Nat → Gate) (t : Nat) :
    road x n G (t+1)=Rule30.step (patch (road x n G t) n G t) := by
  by_cases h : t<155
  · rw [patch,if_pos h,show road x n G t=run x t by rw [road,if_pos h]]
    by_cases e : t+1<155
    · rw [road,if_pos e];rfl
    rw [show t=154 by omega]
    exact after x n G 0
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
  rw [Nat.add_assoc,after,after,patch,if_neg (by omega),show 155+i-155=i by omega,flight]

theorem intact (f : finite G n) {j : Int} (l : j≤1) :
    patch x n G t j=x j := by
  rw [patch]
  split
  · rfl
  by_cases h : distance n<(t-155)/129
  · rw [f _ h,show port .wire ((t-155)%129)=0 by simp [port],plain]
  rw [low,if_neg]
  unfold station inlet bearing
  unfold distance at h
  omega

theorem done (f : finite G n) (l : endTime n u≤t) : patch x n G t=x := by
  rw [patch]
  split
  · rfl
  by_cases h : distance n<(t-155)/129
  · rw [f _ h,show port .wire ((t-155)%129)=0 by simp [port],plain]
  have k : 27<(t-155)%129 := by
    unfold distance at h
    unfold endTime at l
    omega
  rw [free _ k,plain]

theorem future (x : Row) (u : Bool) (f : finite G n) (i : Nat) :
    road x n G (endTime n u+i)=run (road x n G (endTime n u)) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [←Nat.add_assoc,roadStep,done (u:=u) f (by omega),ih];rfl

theorem lower (h : Line.Start x n (a,true)) (f : finite G n)
    (l : t≤endTime n (exitBit G n a)) : Lower (road x n G t) 0 (11+t) := by
  induction t with
  | zero =>
    have q := Fork.westward h.1 (13*(n+1))
    rw [show bearing n-41*↑(13*(n+1):Nat)=0 by unfold bearing;omega] at q
    exact q.phase (by omega)
  | succ i ih =>
    have k := ih (by omega)
    have s : Lower (patch (road x n G i) n G i) 0 (11+i) := by
      intro j
      rw [intact f (by omega),k]
    have e : ¬hit (patch (road x n G i) n G i) 0 := by
      rw [hit,intact f (by omega),intact f (by omega)]
      exact (detector h G).2 _ l
    rw [roadStep,←Nat.add_assoc]
    exact s.next e

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Retime
