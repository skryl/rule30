import Rule30.DoubleRelayBobbinTrackHeddleSwitchData

/-! One unguarded incoming bit changes a fixed column indefinitely.
The receiver uses only sites below 34. No bit farther east is constrained.
The first four samples match the high word for both inputs. One tick of
additional history gives a recurring detector with no startup exception. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Switch
open Center.Reverse (word short)
set_option Elab.async false

variable {x : Row}

private theorem initial (h : Ready x) (p : Packet.Has x 2 32 (0x198d8a2ce >>> 2)) :
    (head (x 34)).knows x := by
  have tab : ∀b : Bool,∀j : Fin 35,
      (0x198d8a2ce+2^34*b.toNat : Nat).testBit j.val=
        if j.val=34 then b else (0x198d8a2ce:Nat).testBit j.val := by decide +kernel
  have e : word x 0 35=0x198d8a2ce+2^34*(x 34).toNat := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases l : i<35
    · rw [Center.word_bit _ _ l,Int.zero_add,tab _ ⟨i,l⟩]
      by_cases z : i=34
      · subst i;rfl
      rw [if_neg z]
      by_cases a : i<2
      · rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
        · rw [show (↑(0:Nat):Int)=0 by rfl,h.2.2.1];change false=(0x198d8a2ce:Nat).testBit 0;decide
        rw [show (↑(1:Nat):Int)=1 by rfl,h.2.2.2];change true=(0x198d8a2ce:Nat).testBit 1;decide
      have g := p (i-2) (by omega)
      rw [Nat.testBit_shiftRight,show 2+(i-2)=i by omega,show (2:Int)+↑(i-2)=↑i by omega] at g
      exact g.symm
    have u := Nat.pow_le_pow_right (by decide : 0<2) (show 35≤i by omega)
    have s : 0x198d8a2ce+2^34*(x 34).toNat<2^35 := by cases x 34 <;> decide
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) u),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le s u)]
  cases a : x 34 <;> rw [a] at e
  · change word x 0 (35+1) ∈ [0x198d8a2ce,0x998d8a2ce]
    rcases extension x 35 with g|g <;> rw [g,e] <;> decide
  change word x 0 35 ∈ [0x598d8a2ce]
  rw [e];decide

theorem trace (h : Ready x) (p : Packet.Has x 2 32 (0x198d8a2ce >>> 2)) (t : Nat) :
    sample x t=ideal (x 34) t :=
  path (t:=0) h (initial h p) (checked _) t (Nat.zero_le _)

/-- From round six onward every answer is the actual incoming bit. -/
theorem delivered (h : Ready x) (p : Packet.Has x 2 32 (0x198d8a2ce >>> 2)) :
    ∀n≥6,sample x (11*n)=x 34 := by
  intro n l
  rw [trace h p,ideal,if_neg (by omega : ¬11*n<11)]
  cases x 34
  · rw [if_neg (by decide : ¬false=true),Hold.out,show 11*n%11=0 by omega];decide
  rw [if_pos rfl,if_neg (by omega : ¬11*n<55),if_neg (by omega : ¬11*n<66),
    Hold.out,show 11*n%11=0 by omega];decide

def ring (x : Row) (t : Nat) := sample x t=false ∧ Hold.hit (sample x) (t+1)

private def mark (f : Nat → Bool) (t : Nat) :=
  f t=false ∧ Hold.hit f (t+1)

private instance (f : Nat → Bool) (t : Nat) : Decidable (mark f t) := by
  unfold mark Hold.hit;infer_instance

private theorem pattern (b : Bool) (t : Nat) :
    mark (ideal b) t ↔ b=true ∧ ∃n,t=65+11*n := by
  by_cases l : t<66
  · have d : ∀v : Bool,∀i : Fin 66,mark (ideal v) i.val ↔ v=true ∧ i.val=65 := by
      decide +kernel
    rw [d b ⟨t,l⟩]
    change (b=true ∧ t=65) ↔ _
    apply and_congr_right
    intro _
    constructor
    · exact fun e => ⟨0,by omega⟩
    rintro ⟨n,e⟩;omega
  have e (i : Nat) (g : t≤i) : ideal b i=Hold.out b i := by
    cases b <;> simp [ideal,show ¬i<11 by omega,show ¬i<55 by omega,show ¬i<66 by omega]
  have m : mark (ideal b) t ↔ mark (Hold.out b) t := by
    unfold mark Hold.hit
    rw [e _ (by omega),e _ (by omega),e _ (by omega),e _ (by omega),e _ (by omega)]
  have f : ∀v : Bool,∀i : Fin 11,mark (Hold.out v) i.val ↔ v=true ∧ i.val=10 := by
    decide +kernel
  have a : mark (Hold.out b) t ↔ b=true ∧ t%11=10 := by
    simpa only [mark,Hold.hit,Hold.out,Nat.mod_mod,Nat.mod_add_mod,Nat.add_assoc]
      using f b ⟨t%11,by omega⟩
  rw [m,a]
  apply and_congr_right
  intro _
  constructor
  · exact fun e => ⟨(t-65)/11,by omega⟩
  rintro ⟨n,e⟩;omega

/-- The five successive samples 01011 occur exactly once every eleven
ticks for a high input and never for a low input. -/
theorem recurring (h : Ready x) (p : Packet.Has x 2 32 (0x198d8a2ce >>> 2)) (t : Nat) :
    ring x t ↔ x 34=true ∧ ∃n,t=65+11*n := by
  change mark (sample x) t ↔ _
  rw [show sample x=ideal (x 34) from funext (trace h p)]
  exact pattern _ _

/-- After 77 ticks the stationary queue readout can start in the
same permanent state on both routes. The low route enters at 33. -/
theorem stores (h : Ready x) (p : Packet.Has x 2 32 (0x198d8a2ce >>> 2)) :
    Hold.Safe (run x 77) (x 34) := by
  have v := protectedAt (t:=0) h (initial h p) (checked _)
  simp only [run,Nat.zero_add] at v
  cases e : x 34 <;> rw [e] at v
  · have a : Hold.Safe (run x 33) false := v
    have z := a.cycle 4
    rw [←run_add] at z
    exact z
  exact v

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Switch
