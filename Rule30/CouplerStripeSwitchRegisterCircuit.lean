import Rule30.CouplerStripeSwitchRegisterResult
import Rule30.CouplerStripeSwitchArrivalBook

/-! Four literal packets suffice. At the first hit the opcode
and the independent memory determine two consecutive writes. -/
namespace Rule30.WriteChain.Switch.Register
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Arrival (Program representative)

def number (p : Bool × Bool) : Nat :=
  if p.1 then (if p.2 then 6 else 5) else (if p.2 then 3 else 0)

theorem packed (p : Bool × Bool) :
    Arrival.packet p (p.1 ^^ p.2)=(representative p,false) ∧
    Arrival.index p (p.1 ^^ p.2)=number p := by
  rcases p with ⟨r,s⟩
  cases r <;> cases s <;> exact ⟨rfl,rfl⟩

theorem content (a : Program) (m : Row) (w n : Nat) (p : Bool × Bool)
    (h : a n=some (representative p,false)) (l : 1≤n) (i : Nat) (u : i<249) :
    load w m a (980*↑n+140+↑i)=(Arrival.book (number p)).testBit i := by
  obtain ⟨b,c⟩ := packed p
  rw [←b] at h
  have v := Arrival.literalPacket a n p (p.1 ^^ p.2) h i u
  have e : Arrival.startAt n p (p.1 ^^ p.2)=980*n+140 := by
    rw [Arrival.startAt,Bool.xor_self]
    simp
  rw [c,e,show (↑(980*n+140:Nat):Int)=980*↑n+140 by omega] at v
  rw [load,if_pos (by omega),v]

theorem truth (r s : Bool) :
    (gate (false,false) r,gate (false,true) r,gate (true,false) r,gate (true,true) r)=
      (true,r,!r,false) ∧
    (next (false,false) r s,next (false,true) r s,next (true,false) r s,next (true,true) r s)=
      (!(r && s),r && s,!(r || s),r || !s) := by
  decide +revert +kernel

theorem bijective (p : Bool × Bool) (a b c d e f : Bool) :
    (a,b ^^ gate p a,c ^^ update p a b)=(d,e ^^ gate p d,f ^^ update p d e) ↔
      (a,b,c)=(d,e,f) := by
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨rfl,h,k⟩
    rw [Bool.xor_left_inj] at h
    subst e
    rw [Bool.xor_left_inj] at k
    exact ⟨rfl,rfl,k⟩
  rintro ⟨rfl,rfl,rfl⟩
  exact ⟨rfl,rfl,rfl⟩

theorem Race.andGate (r : Race) (w : Nat) (m : Row) (t : Nat)
    (h : first (r.seed w m) t) (e : r.selected=(false,true)) :
    let x := r.seed w m
    right x (t+11) 307=m 307 ∧ right x (t+11) 306=(m 306 ^^ m 307) ∧
    right x (t+12) 305=(m 305 ^^ (m 307 && m 306)) := by
  obtain ⟨_,_,v,z⟩ := r.result w m _ h
  rw [e,values] at v
  rw [e] at z
  obtain ⟨a,b⟩ := Prod.mk.inj v
  exact ⟨a,(Prod.mk.inj b).1,z⟩

end Rule30.WriteChain.Switch.Register
