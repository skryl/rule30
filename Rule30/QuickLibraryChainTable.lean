import Rule30.QuickLibraryChainSelect

/-!
The same ray gives a four-way time code in four consecutive ticks.
Across the first 46 ticks it also computes all sixteen two-input
Boolean tables into an independent third bit by XOR.
-/
namespace Rule30.Quick.Seven.Library.Chain.Switch
open Braid

def index (m : Nat) := (q m).toNat+2*(r m).toNat

def delay (f : Fin 16) := (0x60190b962021c97044450e4 >>> (6*f.val)) % 64

def answer (f : Fin 16) (m : Nat) := cell m (delay f)

private def vector (i : Nat) :=
  if i=0 then 0x24033136 else if i=1 then 0x2402977f else
  if i=2 then 0x240349c0 else 0x2402dbcc

private theorem add (a b z : Nat) :
    Packet.evolve z (a+b)=Packet.evolve (Packet.evolve z a) b := by
  induction a generalizing z with
  | zero => rw [Nat.zero_add];rfl
  | succ a ih => rw [Nat.succ_add,Packet.evolve,ih];rfl

set_option maxRecDepth 10000
set_option maxHeartbeats 1400000

private theorem samples : ∀ m : Fin 4,
    word (tick m.val+2)=vector m.val ∧
      ((word (tick m.val+1)).testBit 16).toNat+
        2*((word (tick m.val+2)).testBit 14).toNat=m.val := by
  decide +kernel

private theorem table : ∀ i : Fin 4, ∀ f : Fin 16,
    (Packet.evolve (vector i.val) (delay f)).testBit 10=
      ((vector i.val).testBit 10 ^^ f.val.testBit i.val) := by
  decide +kernel

theorem timing : ∀ f : Fin 16, 1≤delay f ∧ delay f≤46 := by decide +kernel

theorem repeats (m t : Nat) : cell (m+4) t=(!cell m t) := by
  have e := (available 3).inverts (tick m+2+t)
  rw [r3,show span 3=1536 by decide] at e
  rw [cell,cell,show tick (m+4)+2+t=1536+(tick m+2+t) by unfold tick;omega,e]

private theorem again (m : Nat) : index (m+4)=index m := by
  have u := relay.cycles available (m+2)
  rw [relay.cycles available m,read,read] at u
  have v := (available 2).inverts (tick m+2)
  have w := (available 2).inverts (span 2+(tick m+2))
  rw [r2] at v w
  rw [v,Bool.not_not] at w
  rw [index,index,u,r,r,show tick (m+4)+2=span 2+(span 2+(tick m+2)) by
    rw [show span 2=768 by decide];unfold tick;omega,w]

theorem phase (m : Nat) : index m=m%4 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : m<4
    · rw [index,q,r,Nat.mod_eq_of_lt h]
      rw [show moving base (tick m+1) 16=(word (tick m+1)).testBit 16 from bit _ 16,
        show moving base (tick m+2) 14=(word (tick m+2)).testBit 14 from bit _ 14]
      exact (samples ⟨m,h⟩).2
    rw [←show index (m-4)=index m by rw [←again,show m-4+4=m by omega],ih _ (by omega)]
    omega

theorem function (f : Fin 16) (m : Nat) :
    answer f m=(cell m 0 ^^ f.val.testBit (index m)) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : m<4
    · rw [answer,cell,cell,Nat.add_zero,phase,Nat.mod_eq_of_lt h,
        show moving base (tick m+2+delay f) 10=(word (tick m+2+delay f)).testBit 10 from bit _ 10,
        show moving base (tick m+2) 10=(word (tick m+2)).testBit 10 from bit _ 10]
      have a : word (tick m+2)=vector m := (samples ⟨m,h⟩).1
      rw [show word (tick m+2+delay f)=Packet.evolve (word (tick m+2)) (delay f) from add _ _ _,
        a]
      exact table ⟨m,h⟩ f
    have v := ih (m-4) (by omega)
    rw [answer] at v
    have a : ∀ i, cell m i=(!cell (m-4) i) := by
      intro i
      have u := repeats (m-4) i
      rwa [show m-4+4=m by omega] at u
    rw [answer,a,a 0,v,←show index (m-4)=index m by rw [←again,show m-4+4=m by omega]]
    simp

theorem restore (m : Nat) : cell m 36=cell m 0 := by
  have e := function 0 m
  rw [answer,show delay 0=36 by decide] at e
  simpa using e

theorem one_hot (m : Nat) :
    cell m 2=(cell m 0 ^^ (q m && r m)) ∧
    cell m 3=(cell m 0 ^^ ((!q m) && (!r m))) ∧
    cell m 4=(cell m 0 ^^ ((!q m) && r m)) ∧
    cell m 5=(cell m 0 ^^ (q m && (!r m))) := by
  change answer 8 m=_ ∧ answer 1 m=_ ∧ answer 4 m=_ ∧ answer 2 m=_
  rw [function,function,function,function,index]
  cases q m <;> cases r m <;> cases cell m 0 <;> decide +kernel

theorem selected_time (m : Nat) :
    cell m (wait (q m)+1)=(cell m 0 ^^ (!prior m)) := by
  have h := one_hot m
  cases e : q m
  · rw [show wait false+1=3 by decide,h.2.1,e,step,e]
    simp
  rw [show wait true+1=2 by decide,h.1,e,step,e]
  simp

theorem cube (n : Nat) (u v w : Bool) :
    ∃ m, 4*n≤m ∧ m<4*n+8 ∧ q m=u ∧ r m=v ∧ cell m 0=w := by
  let i := 4*n+u.toNat+2*v.toNat
  have e : index i=u.toNat+2*v.toNat := by
    rw [phase]
    unfold i
    cases u <;> cases v <;> simp <;> omega
  have j : 4*n≤i ∧ i<4*n+4 := by
    unfold i
    cases u <;> cases v <;> simp <;> omega
  have pick (m : Nat) (h : index m=u.toNat+2*v.toNat) : q m=u ∧ r m=v := by
    unfold index at h
    cases eq : q m <;> cases er : r m <;> cases u <;> cases v <;> simp [eq,er] at h ⊢
  by_cases b : cell i 0=w
  · exact ⟨i,j.1,by omega,(pick i e).1,(pick i e).2,b⟩
  have h := pick (i+4) ((again i).trans e)
  refine ⟨i+4,by omega,by omega,h.1,h.2,?_⟩
  rw [repeats]
  cases g : cell i 0 <;> cases w <;> simp [g] at b ⊢

end Rule30.Quick.Seven.Library.Chain.Switch
