import Rule30.DoubleRelayBobbinTrackHeddleSwitch

/-! Earliest and shortest unclocked readout on site 2. The first
change at tick 61 is the last bit of a distinctive five-tick word.
A different four-tick word recurs indefinitely from tick 65. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Switch
set_option Elab.async false

def bell (f : Nat → Bool) (t : Nat) :=
  f t=false ∧ f (t+1)=true ∧ f (t+2)=false ∧ f (t+3)=true

def flash (f : Nat → Bool) (t : Nat) :=
  f t=false ∧ f (t+1)=true ∧ f (t+2)=false ∧ f (t+3)=false ∧ f (t+4)=false

private def marks (f : Nat → Bool) (t : Nat) :=
  (bell f t ↔ f t=false ∧ Hold.hit f (t+1)) ∧
  (flash f t ↔ False)

private instance (f : Nat → Bool) (t : Nat) : Decidable (bell f t) := by
  unfold bell;infer_instance

private instance (f : Nat → Bool) (t : Nat) : Decidable (flash f t) := by
  unfold flash;infer_instance

private instance (f : Nat → Bool) (t : Nat) : Decidable (Hold.hit f t) := by
  unfold Hold.hit;infer_instance

private instance (f : Nat → Bool) (t : Nat) : Decidable (marks f t) := by
  unfold marks;infer_instance

private theorem flags (b : Bool) (t : Nat) :
    (bell (ideal b) t ↔ ideal b t=false ∧ Hold.hit (ideal b) (t+1)) ∧
    (flash (ideal b) t ↔ b=true ∧ (t=57 ∨ t=61)) := by
  by_cases l : t<66
  · have d : ∀v : Bool,∀i : Fin 66,
        (bell (ideal v) i.val ↔ ideal v i.val=false ∧ Hold.hit (ideal v) (i.val+1)) ∧
        (flash (ideal v) i.val ↔ v=true ∧ (i.val=57 ∨ i.val=61)) := by decide +kernel
    exact d b ⟨t,l⟩
  have e (i : Nat) (g : t≤i) : ideal b i=Hold.out b i := by
    cases b <;> simp [ideal,show ¬i<11 by omega,show ¬i<55 by omega,show ¬i<66 by omega]
  have f : ∀v : Bool,∀i : Fin 11,marks (Hold.out v) i.val := by decide +kernel
  have m : marks (Hold.out b) t := by
    simpa only [marks,bell,flash,Hold.hit,Hold.out,Nat.mod_mod,Nat.mod_add_mod,Nat.add_assoc]
      using f b ⟨t%11,by omega⟩
  rw [show (t=57 ∨ t=61)=False by simp [show t≠57 by omega,show t≠61 by omega],and_false]
  simp only [bell,Hold.hit,flash,Nat.add_assoc,Nat.reduceAdd]
  rw [e _ (by omega),e _ (by omega),e _ (by omega),e _ (by omega),e _ (by omega)]
  simpa only [marks,bell,Hold.hit,flash,Nat.add_assoc,Nat.reduceAdd] using m

variable {x : Row}

theorem short (h : Ready x) (p : Packet.Has x 2 32 (0x198d8a2ce >>> 2)) (t : Nat) :
    bell (sample x) t ↔ x 34=true ∧ ∃n,t=65+11*n := by
  rw [←recurring h p t,ring,show sample x=ideal (x 34) from funext (trace h p)]
  exact (flags _ _).1

theorem early (h : Ready x) (p : Packet.Has x 2 32 (0x198d8a2ce >>> 2)) (t : Nat) :
    flash (sample x) t ↔ x 34=true ∧ (t=57 ∨ t=61) := by
  rw [show sample x=ideal (x 34) from funext (trace h p)]
  exact (flags _ _).2

/-- Every history up to but excluding tick 61 is identical across both
inputs and all tails. The new value at tick 61 is the negated input. -/
theorem first (h : Ready x) (p : Packet.Has x 2 32 (0x198d8a2ce >>> 2)) :
    (∀t<61,sample x t=ideal false t) ∧ sample x 61= !(x 34) := by
  rw [show sample x=ideal (x 34) from funext (trace h p)]
  have f : ∀b : Bool,∀i : Fin 61,ideal b i.val=ideal false i.val := by decide +kernel
  exact ⟨fun t l => f _ ⟨t,l⟩,by cases x 34 <;> decide⟩

/-- Any predicate of the last three samples which ever accepts must
also accept before tick 16 on every orbit, including all low ones. -/
theorem minimal (h : Ready x) (p : Packet.Has x 2 32 (0x198d8a2ce >>> 2))
    (a b c : Bool) : ∃t≤13,sample x t=a ∧ sample x (t+1)=b ∧ sample x (t+2)=c := by
  let pick (u v w : Bool) := [10,12,13,1,9,0,8,2][4*u.toNat+2*v.toNat+w.toNat]!
  have f : ∀r u v w : Bool,
      let i := pick u v w
      i≤13 ∧ ideal r i=u ∧ ideal r (i+1)=v ∧ ideal r (i+2)=w := by
    unfold pick;decide +kernel
  rw [show sample x=ideal (x 34) from funext (trace h p)]
  exact ⟨pick a b c,f _ _ _ _⟩

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Switch
