import Rule30.DoubleRelayBobbinTrackFlareEchoWave

/-! A single Boolean reading, the OR of two adjacent sites, reconstructs
both sites in the middle of a long run of readings from the Flare clock.
The certificate permits *both* exterior bits to change freely every tick. -/
namespace Rule30.DoubleRelay.Bobbin.Track.FlareEcho.Diode
open Rotor.Front.Pair.Compass.Queue.Flare
open Center.Masks
open Center.Reverse (word short)
set_option Elab.async false

def sensor (x : Row) := x (-6) || x (-5)
def note (j : Nat) := (0x64d:Nat).testBit (j%11)
def fits (x : Row) (p n : Nat) := ∀j≤n,sensor (run x j)=note (p+j)
def good (x : Row) := ∃p,fits x p 5

variable {x : Row} {j m p q n : Nat}

theorem clock (j : Nat) : note j=(bit (6+39*↑j) || bit (7+39*↑j)) := by
  have tab : ∀i : Fin 11,note i.val=(bit (6+39*↑i.val) || bit (7+39*↑i.val)) := by
    decide +kernel
  have h := tab ⟨j%11,by omega⟩
  simp only [note,Nat.mod_mod] at h
  rw [same (i:=6+39*↑j) (j:=6+39*↑(j%11:Nat)) (by omega),
      same (i:=7+39*↑j) (j:=7+39*↑(j%11:Nat)) (by omega)]
  exact h

theorem shift (a : p%11=q%11) : note p=note q := by rw [note,note,a]

theorem unique (h : ∀i<5,note (p+i)=note (q+i)) : p%11=q%11 := by
  have tab : ∀a b : Fin 11,(∀i : Fin 5,note (a.val+i.val)=note (b.val+i.val)) → a.val=b.val :=
    by decide +kernel
  refine tab ⟨p%11,by omega⟩ ⟨q%11,by omega⟩ ?_
  intro i
  exact (shift (q:=p+i.val) (by dsimp;omega)).trans
    ((h _ i.isLt).trans (shift (by dsimp;omega)))

theorem fits.later (h : fits x p n) (l : j+m≤n) : fits (run x j) (p+j) m := by
  intro i a
  rw [←run_add,h _ (by omega),Nat.add_assoc]

/-- Five overlapping readings suffice to synchronize adjacent windows. -/
theorem locked (h : ∀i≤n,good (run x i)) : ∃p,fits x p (n+5) := by
  induction n with
  | zero => exact h 0 (by omega)
  | succ n ih =>
    obtain ⟨p,e⟩ := ih (fun i a => h _ (by omega))
    obtain ⟨q,f⟩ := h (n+1) (by omega)
    have v : (p+(n+1))%11=q%11 := by
      apply unique
      intro i a
      rw [←f _ (by omega),←run_add,e _ (by omega),Nat.add_assoc]
    refine ⟨p,fun i a => ?_⟩
    by_cases b : i≤n+5
    · exact e _ b
    rw [show i=n+1+5 by omega,run_add,f _ (by decide)]
    exact shift (by omega)

/-- Bit z of each table certifies a statement on a possible 11-site word z.
A different reading already makes the prescribed clock impossible. -/
private def mask (j : Nat) :=
  let z := zeroes 11 0 &&& zeroes 11 1
  if note j then z else full 11 ^^^ z

private def correct (j : Nat) :=
  repeatBlock 4 (2^((bit (6+39*↑j)).toNat+2*(bit (7+39*↑j)).toNat)) 9

private def seed (p j : Nat) :=
  mask (p+j) ||| (if j=17 then correct (p+j) else 0)

private def chain (p j : Nat) : Nat → Nat
  | 0 => seed p j
  | n+1 =>
    let v := chain p (j+1) n
    seed p j ||| (pre 11 false v &&& pre 11 true v)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem table : ∀p : Fin 11,chain p.val 0 24=full 11 := by decide +kernel

private theorem decode (h : sensor x=note j)
    (a : (mask j).testBit (word x (-6) 11)=true) : False := by
  have r := short x (-6) 11
  have u : (zeroes 11 0 &&& zeroes 11 1).testBit (word x (-6) 11)= !sensor x := by
    rw [Nat.testBit_and,zeroes_bit (by decide) r,zeroes_bit (by decide) r,
      Center.word_bit _ _ (by decide),Center.word_bit _ _ (by decide)]
    change (!x (-6) && !x (-5))= !(x (-6) || x (-5))
    cases x (-6) <;> cases x (-5) <;> rfl
  rw [mask] at a
  split at a
  · simp_all
  rw [Nat.testBit_xor,full_bit,decide_eq_true r,u,h] at a
  simp_all

private theorem exactBits
    (a : (correct j).testBit (word x (-6) 11)=true) :
    x (-6)=bit (6+39*↑j) ∧ x (-5)=bit (7+39*↑j) := by
  have l : word x (-6) 11 < 4*2^9 := short ..
  rw [correct,repeat_bit,decide_eq_true l,Bool.true_and,Nat.testBit_two_pow,
    decide_eq_true_eq] at a
  have r : word x (-6) 11%4=(x (-6)).toNat+2*(x (-5)).toNat := by
    rw [word,word,show (-6:Int)+1= -5 by decide]
    cases x (-6) <;> cases x (-5) <;> simp <;> omega
  rw [r] at a
  have aux : ∀ u v w z : Bool,w.toNat+2*z.toNat=u.toNat+2*v.toNat → u=w ∧ v=z := by
    decide
  exact aux _ _ _ _ a

private theorem walk (g : fits x p 24) (a : j+n=24)
    (h : (chain p j n).testBit (word (run x j) (-6) 11)=true) :
    run x 17 (-6)=bit (6+39*↑(p+17)) ∧ run x 17 (-5)=bit (7+39*↑(p+17)) := by
  have s (j : Nat) (hj : j≤24) (b : (seed p j).testBit (word (run x j) (-6) 11)=true) :
      run x 17 (-6)=bit (6+39*↑(p+17)) ∧ run x 17 (-5)=bit (7+39*↑(p+17)) := by
    rw [seed,Nat.testBit_or,Bool.or_eq_true] at b
    rcases b with e|e
    · exact False.elim (decode (g _ (by omega)) e)
    split at e
    · subst j;exact exactBits e
    simp at e
  induction n generalizing j with
  | zero => exact s _ (by omega) h
  | succ n ih =>
    rw [chain,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with b|b
    · exact s _ (by omega) b
    apply ih (j:=j+1) (by omega)
    · apply pre_step (run x j) (-7) 11
      rw [Nat.testBit_and,Bool.and_eq_true] at b
      cases run x j (-7)
      · exact b.1
      exact b.2

/-- On an arbitrary Rule 30 orbit, twenty-five consecutive readings of
the quiet clock recover the complete pair of cells at the 18th tick. -/
theorem recover (h : fits x p 24) :
    run x 17 (-6)=bit (6+39*↑(p+17)) ∧ run x 17 (-5)=bit (7+39*↑(p+17)) := by
  have g : fits x (p%11) 24 := fun i a => (h _ a).trans (shift (by omega))
  have w := walk (j:=0) (n:=24) g rfl (by
    rw [show chain (p%11) 0 24=full 11 from table ⟨p%11,by omega⟩,full_bit]
    exact decide_eq_true (short ..))
  exact ⟨w.1.trans (same (by omega)),w.2.trans (same (by omega))⟩

end Rule30.DoubleRelay.Bobbin.Track.FlareEcho.Diode
