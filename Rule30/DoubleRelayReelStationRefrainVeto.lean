import Rule30.DoubleRelayReelStationRefrainRun

/-! Both data ones are necessary on both launches. The first listening
bit can move the alarm forward by a full round. The second can suppress
it forever, while leaving both 0110 words intact. -/
namespace Rule30.DoubleRelay.Reel.Station.Refrain
open HiddenTile.Holly.Home
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

def base (b : Bool) := if b then period else 0
def test (x : Row) (b : Bool) (p : Pin) := p.change x (base b)
def early (b : Bool) (p : Pin) (t : Nat) := b=false ∧ p=.enable ∧ t=910

variable {x : Row} {i : Nat}

theorem target (g : Live x flow 0 idle true) (b : Bool) :
    Live (run x (base b)) flow b.toNat (true,b) true := by
  cases b
  · exact g
  exact firstReturn g

private theorem low (k : Nat) (h : 0<k) : flow k=false := by simp [flow,Nat.ne_of_gt h]

private theorem noMore (g : Live x flow 0 idle true) (p : Pin) (b : Bool) (k : Nat) :
    ¬marked (p.returned (run x (base b))) k := by
  have z := written p (target g b)
  cases b
  · cases k with
    | zero => rw [markedAt z];cases p <;> decide
    | succ k =>
      have d := z.next
      rw [low (false.toNat+1) (by decide)] at d
      rw [show k+1=1+k by omega,shifted,Nat.mul_one,lock d (fun j l => low _ (by omega))]
      cases p <;> decide
  · rw [low _ (by decide)] at z
    rw [lock z (fun j l => low _ (by omega))]
    cases p <;> decide

theorem quiet (g : Live x flow 0 idle true) (p : Pin) (b : Bool) (t : Nat) :
    ¬watch (p.returned (run x (base b))) t := by
  rw [(written p (target g b)).heard]
  rintro ⟨k,_,m⟩
  exact noMore g p b k m

theorem after (g : Live x flow 0 idle true) (p : Pin) (b : Bool) (u : Nat) :
    let y := p.edit (run x (base b))
    (watch y u ↔ early b p (base b+66+u)) ∧
      (lamp.fires (run y u) ↔ early b p (base b+66+u)) := by
  dsimp only
  by_cases l : u<12162
  · have d := beforeReturn p (target g b) u l
    have a : phase (p.effect b)=0 ↔ b=false ∧ p=.enable := by cases b <;> cases p <;> decide
    have v : watch (p.edit (run x (base b))) u ↔ early b p (base b+66+u) := by
      rw [d,a,early]
      cases b <;> simp [base,and_comm] <;> omega
    refine ⟨v,⟨fun h => v.mp (lamp.confirmed h),fun h => ?_⟩⟩
    obtain ⟨rfl,e⟩ := d.mp (v.mpr h)
    exact fires p (target g b) e
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  have e : ¬watch (p.edit (run x (base b))) (12162+v) := by
    rw [Wire.resume]
    exact quiet g p b v
  have q : ¬early b p (base b+66+(12162+v)) := by unfold early;omega
  exact ⟨iff_of_false e q,iff_of_false (fun a => e (lamp.confirmed a)) q⟩

theorem agrees (x : Row) (p : Pin) (b : Bool) (t : Nat) (l : t<base b+668) :
    test x b p t sensor=run x t sensor := by
  rw [test,Pin.change,trial]
  split
  · rfl
  rw [before _ _ _ (by omega),←run_add,show base b+(66+(t-(base b+66)))=t by omega]

private theorem impossible (g : Live x flow 0 idle true) (p : Pin) (b : Bool) (t : Nat)
    (l : t<base b+66) : ¬observed (test x b p) t := by
  intro w
  by_cases h : t+4096≤base b+668
  · apply (first g).2 t (by cases b <;> unfold base period at l <;> simp at l <;> omega)
    intro u a
    rw [←agrees x p b _ (by omega),w u a]
  let v := base b+658-t
  obtain ⟨u,e⟩ := Nine.high v
  rw [←w _ (by unfold v;omega),show t+(v+u.val)=base b+(658+u.val) by unfold v;omega,
    agrees _ _ _ _ (by omega),run_add,(target g b).ready.blank] at e
  contradiction

theorem veto (g : Live x flow 0 idle true) (p : Pin) (b : Bool) (t : Nat) :
    (observed (test x b p) t ↔ early b p t) ∧ (lamp.fires (test x b p t) ↔ early b p t) := by
  by_cases l : t<base b+66
  · have z : ¬early b p t := by rintro ⟨rfl,_,rfl⟩;exact (by decide : ¬910<base false+66) l
    have a : ¬watch x t := (first g).2 t (by cases b <;> simp [base,period] at l <;> omega)
    refine ⟨iff_of_false (impossible g p b t l) z,iff_of_false ?_ z⟩
    rw [test,Pin.change,trial,if_pos l]
    exact fun e => a (lamp.confirmed e)
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
  rw [test,Pin.change,Wire.atTrial,trial,if_neg (by omega),Nat.add_sub_cancel_left]
  exact after g p b u

theorem inhibit (g : Live x flow 0 idle true) (p : Pin) (b : Bool) (h : p≠.enable) (t : Nat) :
    ¬observed (test x b p) t ∧ ¬lamp.fires (test x b p t) := by
  have n : ¬early b p t := fun e => h e.2.1
  exact ⟨fun h => n ((veto g p b t).1.mp h),fun h => n ((veto g p b t).2.mp h)⟩

theorem switched (g : Live x flow 0 idle true) (b : Bool) :
    packet (test x b .enable (base b+66))=Siren.flag ∧
    listen (test x b .enable (base b+66))=(!b) ∧
    ∀t,observed (test x b .enable) t ↔ b=false ∧ t=910 := by
  have a := (touches (target g b).ready).2.2
  have e : test x b .enable (base b+66)=Pin.enable.edit (run x (base b)) := by
    rw [test,Pin.change,trial,if_neg (by omega),Nat.sub_self,run]
  rw [e]
  exact ⟨a.1,a.2.1,fun t => by rw [(veto g .enable b t).1];simp [early]⟩

end Rule30.DoubleRelay.Reel.Station.Refrain
