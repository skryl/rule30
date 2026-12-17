import Rule30.LampSteerPattern

/-! The first hit dates follow from the two actual positive branches.
The observer has no use for these dates. It tests 10101 on each row. -/
namespace Rule30.LampSteer
open Packet Plan.Packed Quick.Seven.Library.Steer
open Quick.Seven.Library.Steer.Motor
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def Clear (x : Row) (n : Nat) := ∀ t<n, ¬pattern.fires (run x t)

variable {x : Row} {j : Int} {m n a w : Nat}

theorem Clear.add (p : Clear x m) (q : Clear (run x m) n) : Clear x (m+n) := by
  intro t ht
  by_cases e : t<m
  · exact p t e
  rw [show t=m+(t-m) by omega,run_add]
  exact q _ (by omega)

private def keep (n a : Nat) := n-(if a.testBit (n-1) then 1 else 2)

private theorem tick (h : Has x j n a) :
    Has (step x) (j+1) (keep n a) (update 1 a) := by
  intro i hi
  unfold keep at hi
  have l : i+1<n := by split at hi <;> omega
  have u := update_bit (L:=1) (i:=i) (j:=0) a
  simp only [Plan.Packed.bit,Nat.one_mul,Nat.add_zero] at u
  rw [u,step,show j+1+↑i-1=j+↑i by omega,show j+1+↑i+1=j+↑(i+2) by omega,
    show j+1+↑i=j+↑(i+1) by omega,←h i (by omega),←h (i+1) l]
  by_cases r : i+2<n
  · rw [h (i+2) r]
  have high : a.testBit (i+1)=true := by
    rw [show i+1=n-1 by omega]
    split at hi
    · assumption
    · omega
  simp [localRule,high]

/-- The observation begins at offset m in a known prefix of n sites. -/
private def test : Nat → Nat → Nat → Nat → Bool
  | 0,_,_,_ => true
  | t+1,m,n,a =>
    decide (0<m ∧ m+5≤n ∧ (a >>> m)%32≠21) &&
    test t (m-1) (keep n a) (update 1 a)

private theorem verify {t : Nat} (h : Has x j n a) (atSite : j+↑m= -7)
    (ok : test t m n a=true) : Clear x t := by
  induction t generalizing x j m n a with
  | zero => intro u l;omega
  | succ t ih =>
    simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨lo,hi,missing⟩,later⟩ := ok
    have after := ih (tick h) (m:=m-1) (by omega) later
    intro u l
    cases u with
    | succ u =>
      rw [show u+1=1+u by omega,run_add]
      exact after _ (by omega)
    | zero =>
      intro hit
      apply missing
      change (a >>> m)%2^5=21%2^5
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
      by_cases small : i<5
      · have e := pattern_iff.mp hit i small
        rw [run] at e
        rw [Nat.testBit_shiftRight,h _ (by omega),e,show j+↑(m+i:Nat)= -7+↑i by omega]
      simp [small]

private def rail : Nat := 0x30b398ecce7693b9c97e473f81f4e0610b98

private theorem railBits : ∀ i : Fin 144, rail.testBit i.val=base (↑i.val-144) :=
  by decide +kernel

private theorem segment {t d : Nat} (h : Front x (↑d) 4 a) (l : d≤137)
    (ok : test t (137-d) 148 (join 1 144 rail a)=true) : Clear x t := by
  have lo : Has x (↑d-144) 144 rail := by
    intro i hi
    rw [h.rail _ (by omega),wall,show (↑d:Int)-144+↑i-↑d=↑i-144 by omega]
    exact railBits ⟨i,hi⟩
  have hi : Has x (↑d-144+↑(144:Nat)) 4 a := by
    rw [show (↑d:Int)-144+↑(144:Nat)=↑d by omega]
    exact h.word
  exact verify (lo.append hi) (by omega) ok

private theorem before (h : Ready x j w) (l : w%128=83) (far : 19≤j) : Clear x 77 := by
  intro t ht
  obtain ⟨s,r⟩ := protectedStart h l far ht
  exact intact s (fun i _ => r i (by omega))

private theorem westbound {d t : Nat} (h : Present x (↑d) false) (l : d≤137)
    (ok : test t (137-d) 148 (join 1 144 rail 8)=true) : Clear x t :=
  segment ⟨h.below,h.window⟩ l ok

theorem shortClear (h : Ready x 49 w) (on : w%128=83) : Clear x 251 := by
  have a : Clear (run x 77) 65 := segment (d:=56) (a:=4) (t:=65) (enter h on)
    (by decide) (by decide +kernel)
  have b : Present (run x 142) 37 false := west h on
  have c : Clear (run x 142) 65 := westbound (d:=37) (t:=65) b (by decide) (by decide +kernel)
  have q : Present (run (run x 142) 65) 18 false := b.repeat 1
  have e : Clear (run (run x 142) 65) 44 :=
    westbound (d:=18) (t:=44) q (by decide) (by decide +kernel)
  have carry : Clear x 142 := Clear.add (m:=77) (n:=65) (before h on (by decide)) a
  have tail : Clear (run x 142) 109 := Clear.add (m:=65) (n:=44) c e
  exact Clear.add (m:=142) (n:=109) carry tail

theorem longClear (h : Ready x 55 w) (on : w%128=83) : Clear x 299 := by
  have a : Clear (run x 77) 65 :=
    segment (d:=62) (a:=4) (t:=65) (enter h on) (by decide) (by decide +kernel)
  have b : Present (run x 142) 43 false := west h on
  have c : Clear (run x 142) 65 := westbound (d:=43) (t:=65) b (by decide) (by decide +kernel)
  have q : Present (run (run x 142) 65) 24 false := b.repeat 1
  have e : Clear (run (run x 142) 65) 65 :=
    westbound (d:=24) (t:=65) q (by decide) (by decide +kernel)
  have r : Present (run (run x 142) 130) 5 false := b.repeat 2
  have f : Clear (run (run x 142) 130) 27 :=
    westbound (d:=5) (t:=27) r (by decide) (by decide +kernel)
  have g : Clear (run x 142) 130 := Clear.add (m:=65) (n:=65) c e
  have l : Clear (run x 142) 157 := Clear.add (m:=130) (n:=27) g f
  have carry : Clear x 142 := Clear.add (m:=77) (n:=65) (before h on (by decide)) a
  exact Clear.add (m:=142) (n:=157) carry l

end Rule30.LampSteer
