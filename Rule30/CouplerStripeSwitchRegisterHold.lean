import Rule30.CouplerStripeSwitchRegisterRace
import Rule30.CouplerStripeSwitchRegisterWrite

/-! The independent memory word returns literally at every
skipped slot. On the winning slot all sites west of the contact
cone still return. Even in the cone no input distinction is lost. -/
namespace Rule30.WriteChain.Switch.Register
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Arrival (Program)

theorem retained (a : Program) (w : Nat) (m y : Row) (j : Int) (t : Nat)
    (l : 305-↑w≤j) (v : j≤307) (s : ∀k,j<k → k≤307 → m k=y k) :
    (right (load w m a) t j ^^ right (load w y a) t j)=(m j ^^ y j) := by
  have h : Shared (j+1) (load w m a) (load w y a) := by
    intro k b
    by_cases u : k≤307
    · rw [loaded a m w k (by omega) u,loaded a y w k (by omega) u,s k (by omega) u]
    rw [load,load,if_pos (by omega),if_pos (by omega)]
  rw [flip h t,loaded a m w j l v,loaded a y w j l v]

def stride (w : Nat) := 490*2^(w+3)

theorem scheduled (w i : Nat) : time (place w i)=stride w*(i+1) := by
  rw [place,time,stride,Nat.mul_assoc]

theorem ready (m : Row) (w i : Nat) (j : Int) (l : 305-↑w≤j) (u : j≤307) :
    right (idle w m) (stride w*i) j=m j := by
  rw [stride,(idlePeriod m w).times i _ l,idle,if_pos ⟨l,u⟩]

namespace Race

variable (r : Race) (w : Nat) (m : Row)

def seed := load w m (r.program w)
def date := time (place w r.rank)

theorem old (j : Int) (l : 305-↑w≤j) (u : j≤307) : r.seed w m j=m j :=
  loaded _ _ _ _ l u

theorem skipped (i : Nat) (v : i≤r.rank) (j : Int) (l : 305-↑w≤j) (u : j≤307) :
    right (r.seed w m) (stride w*i) j=m j := by
  have b := Nat.mul_le_mul_left (stride w) v
  have z : 490≤stride w := Nat.le_mul_of_pos_right 490 (Nat.pow_pos (by decide))
  rw [seed,(r.comes w).wait _ _ (by rw [scheduled,Nat.mul_succ];omega),ready _ _ _ _ l u]

theorem distant (j : Int) (l : 305-↑w≤j) (u : j≤139) :
    right (r.seed w m) (r.date w) j=m j := by
  rw [seed,date,(r.comes w).wait _ _ (by omega),scheduled,ready _ _ _ _ l (by omega)]

theorem active :
    values (right (idle w m) (r.date w))=values m := by
  rw [date,scheduled,values,values,ready _ _ _ _ (by omega) (by decide),
    ready _ _ _ _ (by omega) (by decide),ready _ _ _ _ (by omega) (by decide)]

theorem answer :
    let p := r.selected
    let x := r.seed w m
    let t := r.date w
    values (right x t)=(m 307,m 306 ^^ gate p (m 307),m 305 ^^ update p (m 307) (m 306)) ∧
    right x (t+1) 305=(m 305 ^^ next p (m 307) (m 306)) :=
  (r.comes w).write _ _ _ (r.active w m)

end Race

end Rule30.WriteChain.Switch.Register
