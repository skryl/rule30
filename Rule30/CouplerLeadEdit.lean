import Rule30.CouplerLeadVote

/-! Diagnostic masks preserving a ready state and cancelling
the scheduled low for each of the three possible late words. -/
namespace Rule30.Coupler.Wicket.Lead
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot Edge)
open QueueVeto.FuseLine (First live pulse)
open Center.Reverse (word short crop)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 420000
set_option Elab.async false
open TrackFront (Reports mark absent)

set_option exponentiation.threshold 4096

variable {x : Row} {a i : Int} {k t : Nat}
variable {m : Nat}

def edit (x : Row) (a : Int) (m : Nat) : Row := fun i =>
  if i<a then x i else x i ^^ m.testBit (i-a).toNat

def cool (w : Nat) := (w%16==10 || w%16==14) &&
  (mask 0).testBit (w%256) && !hot w

def admissible (m : Nat) := decide (m<2048) && cool (0x1fe ^^^ m) &&
    cool (0x2fe ^^^ m) && cool (0x6fe ^^^ m)

theorem selected : [4,32,64,128,256,512,160,544,640,672].all admissible=true :=
  by decide +kernel

theorem editWord (x : Row) (a : Int) (l : m<2048) :
    word (edit x a m) a 11=word x a 11 ^^^ m := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor]
  by_cases e : j<11
  · rw [word_bit _ _ e,word_bit _ _ e,edit,if_neg (by omega),
      show (a+↑j-a).toNat=j by omega]
  have s := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 11≤j)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) s),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) s),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le l s)]
  rfl

theorem inhibited (b : Base x a 2) (c : cool (word x a 11)=true) :
    Ready x a ∧ ¬Low x a 0 ∧ ¬Low x a 1 := by
  simp only [cool,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true'] at c
  obtain ⟨⟨v,g⟩,f⟩ := c
  rw [show (16:Nat)=2^4 by decide,Port.shrink _ _ _ _ (by decide)] at v
  rw [show (256:Nat)=2^8 by decide,Port.shrink _ _ _ _ (by decide)] at g
  have r : Gate x a := ⟨b,.inr v⟩
  have e := (start r).mp g
  have d := word_bit x a (show 3<4 by decide)
  have p : x (a+3)=true := by
    rcases v with v|v <;> rw [v] at d <;> exact d.symm.trans (by decide)
  have h : Ready x a := ⟨r,by simp [e,p],fun u => False.elim (e u)⟩
  refine ⟨h,by simp [Low,run,p],?_⟩
  intro y
  have z := (read h p).mp y
  exact Bool.false_ne_true (f.symm.trans z)

theorem cancel (h : Ready x a) (e : Warning x a) (g : admissible m=true) :
    Ready (edit x a m) a ∧ ¬Low (edit x a m) a 0 ∧ ¬Low (edit x a m) a 1 := by
  simp only [admissible,Bool.and_eq_true,decide_eq_true_eq] at g
  obtain ⟨⟨⟨l,f⟩,r⟩,p⟩ := g
  apply inhibited
  · intro i c;rw [edit,if_pos c,h.1.1 i c]
  rw [editWord _ _ l]
  rcases e with e|e|e
  · rwa [←e]
  · rwa [←e]
  rwa [←e]

end Rule30.Coupler.Wicket.Lead
