import Rule30.GridRevisitClockRailEightIdle

/-!
Rule out the eight-cell word on every window that overlaps or
follows the shutdown. The clock is exact through the first 225
ticks of the 232-tick cap at site −6. The small calculation below
includes the overlap with the permanent high that follows it.
-/
namespace Rule30.Grid.Revisit.ClockRail.Eight
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000

variable {p m w s n d i k t r q : Nat} {y : Row} {b : Bool}
open HiddenTile.Restart (Past Bar)
set_option exponentiation.threshold 1500

def ending (w : Nat) : Nat → Nat
  | 0 => 255
  | n+1 => (w.testBit (923+n)).toNat + 2*ending (HiddenTile.tick w) n

def suffix := ending Cap.stamp 232
theorem noEnd : ∀u : Fin 232,¬∀j : Fin 8,suffix.testBit (u.val+j.val)=word j.val := by
  decide +kernel
theorem firstSeven : ∀u : Fin 7,suffix.testBit u.val=idle (8+u.val) (486+u.val) := by
  decide +kernel

theorem checker {z : Row} (h : Past z 1) (t : Nat) :
    Rule30.run z t (-6)=true := by
  have b : Bar z 0 (-6-↑t) 0 := fun j _ a => h j (by omega)
  simpa only [Nat.zero_add] using b.move (by decide) t (-6) (by omega) (by decide)

theorem bit (b : Bool) (v : Nat) :
    (b.toNat+2*v).testBit 0=b ∧ ∀t,(b.toNat+2*v).testBit (t+1)=v.testBit t := by
  cases b <;> simp [Nat.testBit_zero,Nat.testBit_succ,Bool.toNat,Nat.add_comm]
  rw [show (1+2*v)/2=v by omega];simp

theorem endTrace (h : Cap.last w m y) (g : Past (Rule30.run y m) 1) (l : t<m+8) :
    Rule30.run y t (-6)=(ending w m).testBit t := by
  induction m generalizing y w t with
  | zero =>
    rw [Rule30.run] at g
    rw [ending,checker g]
    exact (by decide : ∀s : Fin 8,true=(255:Nat).testBit s.val) ⟨t,l⟩
  | succ m ih =>
    rw [ending]
    cases t with
    | zero =>
      have a := h (923+m) (by omega)
      rw [show -928-↑(m+1:Nat)+↑(923+m:Nat)=(-6:Int) by omega] at a
      exact a.trans (bit _ _).1.symm
    | succ t =>
      rw [(bit _ _).2,Nat.add_comm t,run_add]
      exact ih (Cap.step h) (by rw [←run_add,Nat.add_comm 1];exact g) (by omega)

theorem data (h : Cap.Idle y p r) (v : Nat) (l : v<240) :
    Rule30.run (Cap.close y p r) (r+v) (-6)=suffix.testBit v := by
  rw [run_add]
  exact endTrace (m:=232) h.endWord (by rw [←run_add];exact Pair.done h) l

theorem before (h : Cap.Idle y p r) (l : t<r+7) :
    Rule30.run (Cap.close y p r) t (-6)=Pair.nominal p r t := by
  by_cases k : t≤r
  · exact Pair.before h k
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show r≤t by omega)
  have a := h.aligned
  rw [data h _ (by omega),firstSeven ⟨v,by omega⟩,Pair.nominal,idle,idle]
  dsimp only
  rw [←phase (8+v),←phase (p+(r+v)),show (p+(r+v))%15=(8+v)%15 by omega,
      show ((-227-↑r+↑(r+v:Nat):Int)%713).toNat%713=(486+v)%713 by omega]

theorem endQuiet (h : Cap.Idle y p r) : ¬rings (Cap.close y p r) (-6) := by
  rintro ⟨t,z⟩
  by_cases l : t<r
  · exact noEarly (fun u v => before h (by omega)) z
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show r≤t by omega)
  by_cases a : v<232
  · apply noEnd ⟨v,a⟩
    intro j
    rw [←data h (v+j.val) (by omega),←Nat.add_assoc]
    exact z _ j.isLt
  have b := z 0 (by decide)
  rw [Nat.add_zero,show r+v=r+232+(v-232) by omega,run_add,checker (Pair.done h)] at b
  contradiction

end Rule30.Grid.Revisit.ClockRail.Eight
