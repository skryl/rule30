import Rule30.QuickMixerArrival

/-!
Thirty first-report times on a common left clock. The default row
reports at slot 29. Each earlier slot uses a single-cell change
to that same row. The detector remains active every 108 ticks
thereafter in every case.
-/
namespace Rule30.Quick.Seven.Mixer.Delay

def base := 0x30980000000000000000000000000000000000000001b200000003ff03d401800000000000000000c9fa1676a9234aa80b4542d41afd12600c1d8078d9fd0e5d64726ad699211135a5994671e652843804000003a2383d4a3acc6046e05c8f3af80000098a5e718880f6a0d70381f02809a9aa8
def site (j : Fin 29) := ((0x38fcaeb9a6e8298e4f8da1b7edba68985695774dd4c4b5163e0e2320aa2747a17c480a013:Nat) >>> (10*j.val)) % 1024
def replacement (j : Fin 29) := base ^^^ 2^(site j-1)
def initial (x : Nat) := setUp (rail watch 1 0) x

set_option maxRecDepth 15000
set_option exponentiation.threshold 1024
set_option maxHeartbeats 14000000

private theorem size : ∀ j : Fin 29,
    17≤site j ∧ site j≤922 ∧ (replacement j)%65536=39592 := by
  decide +kernel

private theorem member {x : Nat} (a : x%65536=39592) :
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

theorem fixed_tails : ∃ k d : Nat, 0<d ∧
    ∀ y, (y=base ∨ ∃ j, y=replacement j) →
      (∀ i : Nat, k≤i → initial y (-↑(i+d))=initial y (-↑i)) ∧
      ∀ i : Nat, 922≤i → initial y (1+↑i)=false := by
  obtain ⟨k,d,a,_,q⟩ := periodic watch 1
  refine ⟨k,d,a,?_⟩
  intro y l
  constructor
  · intro i h
    rw [initial,setUp,Decade.west,Decade.west]
    exact q i h
  intro i h
  have w : y<2^922 := by
    rcases l with rfl|⟨j,rfl⟩
    · decide +kernel
    exact (show ∀ j : Fin 29, replacement j<2^922 by decide +kernel) j
  rw [initial,setUp,Decade.east]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le w
    (Nat.pow_le_pow_right (by decide : 0<2) h))

theorem range (j : Fin 29) : 17≤site j ∧ site j≤922 := ⟨(size j).1,(size j).2.1⟩

theorem trigger (j : Fin 29) :
    let z := initial (replacement j)
    (∀ i, z i=if i=↑(site j) then !(initial base i) else initial base i) ∧
    (∀ t, t<101+108*j.val → ¬(mark false).fires (run z t)) ∧
    (∀ t, (mark false).fires (run z (101+108*j.val+t)) ↔ t%108=0) := by
  refine ⟨single j,?_,?_⟩
  · intro t h
    rw [changed]
    rintro ⟨i,l,e⟩
    omega
  intro t
  rw [changed]
  constructor
  · rintro ⟨i,l,e⟩
    omega
  intro h
  exact ⟨j.val+t/108,by omega,by omega⟩

end Rule30.Quick.Seven.Mixer.Delay
