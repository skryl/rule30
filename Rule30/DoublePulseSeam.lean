import Rule30.DoublePulseLead
import Rule30.DoublePulse
import Rule30.DoubleDetector

/-!
Excluding every later time code needs only two facts. No code overlaps
another by a shift of one through five ticks. Every code contains two
consecutive ones among its seven most recent samples, while site zero
never has consecutive ones after reaching the terminal clock.
-/
namespace Rule30.Double.Pulse
open Rotor.Front.Pair.Compass

private theorem from_agrees {a : Nat → Bool} {r : Nat} (v : Fin 4)
    (ok : ∀ i : Fin 9, r.testBit i.val=slot v i.val)
    (h : agrees a r=true) : ∀ i<9, a i=slot v i := by
  rw [agrees,decide_eq_true_eq] at h
  exact fun i hi => (h ⟨i,hi⟩).trans (ok ⟨i,hi⟩)

theorem from_positive {a : Nat → Bool} (h : decode a≠0) :
    ∃ v : Fin 4, v.val≠0 ∧ ∀ i<9, a i=slot v i := by
  unfold decode at h
  split at h
  · rename_i e
    exact ⟨1,by decide,from_agrees 1 (by decide) e⟩
  split at h
  · rename_i e
    exact ⟨2,by decide,from_agrees 2 (by decide) e⟩
  split at h
  · rename_i e
    exact ⟨3,by decide,from_agrees 3 (by decide) e⟩
  contradiction

private theorem separate (u v : Fin 4) (hu : u.val≠0) (hv : v.val≠0)
    (d : Fin 6) (p : 0<d.val) :
    ∃ i : Fin 9, d.val+i.val<9 ∧ slot u i.val ≠ slot v (d.val+i.val) := by
  apply Classical.byContradiction
  intro no
  have neg : ∀ i : Fin 9, ¬(d.val+i.val<9 ∧ slot u i.val ≠ slot v (d.val+i.val)) :=
    fun i e => no ⟨i,e⟩
  clear no
  revert neg
  revert u v hu hv d p
  decide +kernel

private theorem adjacent (v : Fin 4) (hv : v.val≠0) :
    ∃ i : Fin 6, slot v i.val=true ∧ slot v (i.val+1)=true := by
  apply Classical.byContradiction
  intro no
  have neg : ∀ i : Fin 6, ¬(slot v i.val=true ∧ slot v (i.val+1)=true) :=
    fun i e => no ⟨i,e⟩
  clear no
  revert neg
  revert v hv
  decide +kernel

/-- A sparse preamble cannot report a tag. -/
theorem decode_sparse (a : Nat → Bool) (h : ∀ i<6, a i=true → a (i+1)=false) :
    decode a=0 := by
  apply Classical.byContradiction
  intro e
  obtain ⟨v,hv,read⟩ := from_positive e
  obtain ⟨⟨i,hi⟩,u,w⟩ := adjacent v hv
  have p := h i hi ((read i (by omega)).trans u)
  exact Bool.noConfusion (p.symm.trans ((read (i+1) (by omega)).trans w))

theorem isolated {w : Nat} (hw : w%512=167) (j : Nat)
    (h : run (seed w) j 0=true) : run (seed w) (j+1) 0=false := by
  have a : w.testBit 0=true := by rw [Nat.testBit_zero,decide_eq_true_eq];omega
  have b : w.testBit 1=true := by
    rw [Nat.testBit_succ,Nat.testBit_zero,decide_eq_true_eq];omega
  have r : Quick.Ready w := by simp [Quick.Ready,a,b]
  have left : run (seed w) j (-1)=true := by
    rw [show run (seed w) j (-1)=run (Quick.Decade.row w) j (-1+1)
      from Switch.translate _ _ _ _,show (-1+1:Int)=0 by decide]
    cases z : run (Quick.Decade.row w) j 0 with
    | true => rfl
    | false =>
      rw [show run (seed w) j 0=run (Quick.Decade.row w) j (0+1)
        from Switch.translate _ _ _ _,show (0+1:Int)=1 by decide,Quick.Decade.low r _ z] at h
      contradiction
  change (run (seed w) j (-1) ^^ (run (seed w) j 0 || run (seed w) j 1))=false
  rw [left,h]; rfl

theorem decode_after (w n : Nat) (tag : Nat → Fin 4) (X : Int → Bool)
    (hw : w%512=167) (nz : (tag 0).val≠0)
    (past : ∀ j : Nat, j<9 → X (-↑j)=sample n tag j)
    (later : ∀ j : Nat, X ↑j=run (seed w) j 0) (t : Int) (pos : 0<t) :
    decode (fun i => X (t-i))=0 := by
  apply Classical.byContradiction
  intro e
  obtain ⟨v,hv,read⟩ := from_positive e
  by_cases short : t<6
  · obtain ⟨⟨i,hi⟩,l,bad⟩ := separate (tag 0) v nz hv ⟨t.toNat,by omega⟩ (by change 0<t.toNat; omega)
    change t.toNat+i<9 at l
    apply bad
    have a := read (t.toNat+i) l
    rw [show t-↑(t.toNat+i:Nat)= -↑i by omega,past _ hi,sample,
      show i/64=0 by omega,if_pos (Nat.zero_le _),show i%64=i by omega] at a
    exact a
  obtain ⟨⟨i,hi⟩,u,v'⟩ := adjacent v hv
  have a := (read i (by omega)).trans u
  have b := (read (i+1) (by omega)).trans v'
  let j := (t-i-1).toNat
  rw [show t-↑(i+1:Nat)=↑j by unfold j;omega,later] at b
  rw [show t-(i:Int)=↑(j+1:Nat) by unfold j;omega,later,isolated hw j b] at a
  contradiction

end Rule30.Double.Pulse
