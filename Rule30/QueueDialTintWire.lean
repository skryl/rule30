import Rule30.QueueDialTintColor

/-! The moving stations deliver the label to a fixed receiver.
The whole stream at this receiver, before external command selection,
depends only on the initial scale. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tint
open Pulse (Word)
open Ruler (frame)
local notation "meter" => Portico.unit
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 600000

theorem small (j : Nat) (l : 2^j<12) :
    ∃k : Nat,0<k ∧ k≤2 ∧
      Flare.bit (78-2*↑(2^j:Nat)-↑k)≠Flare.bit (78+38*↑(2^j:Nat)-↑k) := by
  have h : j<4 := by
    by_cases a : j<4
    · exact a
    have e : (2:Nat)^4≤2^j := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have a : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases a with rfl|rfl|rfl|rfl
  · exact ⟨1,by decide,by decide,by decide⟩
  · exact ⟨1,by decide,by decide,by decide⟩
  · exact ⟨1,by decide,by decide,by decide⟩
  exact ⟨2,by decide,by decide,by decide⟩

variable (p : CTS.Program) (w : Word)

theorem near (j : Nat) : -2*↑(2^j:Nat)-2≤(meter p w).tap j := by
  by_cases g : 12≤2^j
  · have := Skate.closer p w j g;omega
  obtain ⟨k,r,b,y⟩ := small j (by omega)
  let q := meter p w
  let t := 2^j
  let i : Int := -2*↑t-↑k
  have pos : 0<t := Nat.two_pow_pos _
  have u : i<0 := by unfold i;omega
  have e : frame q.x t i=frame Gauge.rail t i := by
    apply Pulse.cone
    intro a l h
    exact Gauge.fixed p w a (by unfold i at h;omega)
  have f : q.row (2^j) i≠q.x i := by
    change q.row t i≠q.x i
    rw [Fast.Clock.row,show q.P=1 from rfl,Nat.one_mul,e,Skate.after,Gauge.fixed p w i u,
      Gauge.rail,show 78+i+40*↑t=78+38*↑t-↑k by unfold i;omega,
      show 78+i=78-2*↑t-↑k by unfold i;omega]
    exact Ne.symm y
  have v : i≤q.tap j := Int.le_of_not_gt fun h => f ((q.change j).2 i h)
  change _≤q.tap j
  unfold i t at v
  omega

def output (s : Nat) := relay p w s (2*(s+1))

theorem endpoints (s : Nat) :
    let x := (Bearing.code p).row w
    Wake.localBit p w s (2*s)=(run x (1+2*s) 0 != Skate.phase s 0) ∧
    Wake.localBit p w s (2*s+1)=(run x (1+2*s) (-1) != Skate.phase s 1) := by
  intro x
  rw [Wake.physical,Wake.physical,show 2*s/2=s by omega,show (2*s+1)/2=s by omega,
    show 2*s%2=0 by omega,show (2*s+1)%2=1 by omega,
    show 1+s+s=1+2*s by omega,
    show ↑(1+s:Nat)-1-↑s-↑(0:Nat)=(0:Int) by omega,
    show ↑(1+s:Nat)-1-↑s-↑(1:Nat)=(-1:Int) by omega]
  exact ⟨rfl,rfl⟩

theorem received (s i d : Nat) (f : s=power p w i*(2*d+1)) :
    output p w s=some (i%3,decide (d=0)) := by
  have u : power p w i≤s := f ▸ Nat.le_mul_of_pos_right _ (by omega)
  have h := near p w (rank p w i)
  rw [←atRank] at h
  unfold power at u
  exact forwarded p w s i d _ f (by omega)

theorem blank (s : Nat) (h : s<Wake.seedTime p w ∨ ¬Wake.seedTime p w ∣ s) :
    output p w s=none := by
  have a (m : Nat) : flash p w s m≠true := by
    intro e
    obtain ⟨i,d,k,_⟩ := (tagged p w s m).mp e
    have g : power p w i≤s := k ▸ Nat.le_mul_of_pos_right _ (by omega)
    have u := ready p w i s g
    apply h.resolve_left (by omega)
    rw [base,k,scaled p w i]
    exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right _ _) _
  unfold output
  generalize 2*(s+1)=n
  induction n with
  | zero => rfl
  | succ n ih => rw [relay,if_neg (a n),ih]

theorem equal (p' : CTS.Program) (w' : Word)
    (e : Wake.seedTime p w=Wake.seedTime p' w') (s : Nat) :
    output p w s=output p' w' s := by
  by_cases h : s<Wake.seedTime p w ∨ ¬Wake.seedTime p w∣s
  · rw [blank p w s h,blank p' w' s (by rwa [←e])]
  have a : Wake.seedTime p w≤s := Nat.le_of_not_gt fun f => h (.inl f)
  have b : Wake.seedTime p w∣s := Classical.byContradiction fun f => h (.inr f)
  obtain ⟨k,g⟩ := b
  have l : 0<k := by
    by_cases h : k=0
    · rw [h,Nat.mul_zero] at g
      rw [base] at a
      have := positive p w 0
      omega
    omega
  obtain ⟨i,d,f⟩ := Ruler.decompose k l
  have y : s=power p w i*(2*d+1) := by rw [scaled,←base,Nat.mul_assoc,←f,←g]
  have z : s=power p' w' i*(2*d+1) := by rw [scaled,←base,←e,Nat.mul_assoc,←f,←g]
  rw [received p w s i d y,received p' w' s i d z]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tint
