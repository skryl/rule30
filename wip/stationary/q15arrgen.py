from q15slots import *
x=read('beam3.log',29)
H=[18,39,71,94,121,156,169,199,225,247,277,300,331,310,374,420,388,417,441,506,538,565,590,610,641,666,696,810,910]
print(len(H),[sim(x^(1<<j),33)for j in H]);assert [sim(x^(1<<j),33)for j in H]==list(range(29))
P=sum((j+1)<<(10*i) for i,j in enumerate(H))
p='arrival/Rule30/QuickMixerDelay.lean'
with open(p,'w') as f:
 print(f'''import Rule30.QuickMixerArrival

/-!
Thirty first-report times on a common left clock. The default row
reports at slot 29. Each earlier slot uses a single-cell change
to that same row. The detector remains active every 108 ticks
thereafter in every case.
-/
namespace Rule30.Quick.Seven.Mixer.Delay

def base := {hex(x)}
def site (j : Fin 29) := (({hex(P)}:Nat) >>> (10*j.val)) % 1024
def replacement (j : Fin 29) := base ^^^ 2^(site j-1)
def initial (x : Nat) := setUp (rail watch 1 0) x

set_option maxRecDepth 15000
set_option maxHeartbeats 14000000

private theorem size : ∀ j : Fin 29,
    17≤site j ∧ site j≤922 ∧ (replacement j)%65536=39592 := by
  decide +kernel

private theorem member {{x : Nat}} (a : x%65536=39592) :
    Lifetime.InBox x (Sampler.rear false 0) := by
  refine ⟨⟨39,by decide⟩,a.trans ?_⟩
  decide +kernel

private theorem early : ∀ j : Fin 29, check (Sampler.resume (replacement j)) j.val=true := by
  decide +kernel

private theorem last : check (Sampler.resume base) 29=true := by
  decide +kernel

theorem unchanged (t : Nat) :
    (mark false).fires (run (initial base) t) ↔ ∃ i, 29≤i ∧ t=101+108*i :=
  arrival (wired (n:=1) period) (member (by decide)) last t

theorem changed (j : Fin 29) (t : Nat) :
    (mark false).fires (run (initial (replacement j)) t) ↔ ∃ i, j.val≤i ∧ t=101+108*i :=
  arrival (wired (n:=1) period) (member (size j).2.2) (early j) t

theorem single (j : Fin 29) (i : Int) :
    initial (replacement j) i=
      if i=↑(site j) then !(initial base i) else initial base i := by
  have a := (size j).1
  by_cases s : i≤0
  · simp [initial,setUp,Decade.packed,s,show i≠↑(site j) by omega]
  obtain ⟨k,rfl⟩ : ∃ k : Nat, i=1+↑k := ⟨(i-1).toNat,by omega⟩
  simp only [initial,setUp,Decade.east,replacement,Nat.testBit_xor]
  by_cases e : k=site j-1
  · rw [e,Nat.testBit_two_pow_self,if_pos (by omega)]
    cases base.testBit (site j-1) <;> rfl
  rw [Nat.testBit_two_pow_of_ne (by omega),if_neg (by omega)]
  simp

end Rule30.Quick.Seven.Mixer.Delay''',file=f)
