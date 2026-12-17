import Rule30.LampSpinePrefix

/-!
Between literal hits the path follows data sites. The return from
each hit goes to site one. Flipping that register copy temporarily
breaks the equality of the two copies. Even this comparison preserves
the wall and rejoins the enabled clock in eight ticks.
-/
namespace Rule30.Quick.LampSpine
open LampLoop (alter)
open LampRelay (literal)
open LampTwice (Output)
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 11000

variable {x i j : Nat}

private theorem recovery (h : Ready x) (a : enable x=false) :
    (sweep (vary x 0) 7).testBit 0=false ∧ Pace.Active (Quick.next (vary x 0)) := by
  have g : ∀ i : Fin 256, let y := vary (8*i.val) 0
      (sweep y 7).testBit 0=false ∧
      (Quick.next y).testBit 0=true ∧ (Quick.next y).testBit 1=true := by decide +kernel
  let v := x%2048
  have l : v<2048 := Nat.mod_lt _ (by decide)
  have b : Agree x v 11 := Agree.truncate x 11
  have m : x%8=0 := by
    have r : Agree x (x%8) 3 := Agree.truncate x 3
    have s : Agree (x%8) x 3 := fun t k => (r t k).symm
    rw [enable,r 0 (by decide)] at a
    exact (show ∀ z : Fin 8, Ready z.val → z.val.testBit 0=false → z.val=0 by decide)
      ⟨x%8,by omega⟩ (s.ready (by decide) h) a
  have p := g ⟨v/8,by omega⟩
  dsimp only at p
  rw [show 8*(v/8)=v by unfold v;omega] at p
  have q : Agree (sweep (vary x 0) 7) (sweep (vary v 0) 7) 4 := (xor b 0).sweep
  have z : Agree (Quick.next (vary x 0)) (Quick.next (vary v 0)) 3 := (xor b 0).sweep
  have t := (z 0 (by decide)).trans p.2.1
  exact ⟨(q 0 (by decide)).trans p.1,
    ⟨⟨(z 1 (by decide)).trans (p.2.2.trans t.symm),
      fun u => Bool.noConfusion (t.symm.trans u)⟩,t⟩⟩

theorem valid.alternate (p : valid x i) :
    (sweep (vary x i) 7).testBit 0=false ∧ Pace.Active (Quick.next (vary x i)) := by
  rcases p.correct with ⟨h,⟨a,rfl⟩|⟨a,l,m,_⟩⟩
  · exact recovery h a
  have t : (vary x i).testBit 0=true := by
    rw [vary,Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false (by omega),Bool.xor_false]
    exact a
  have z : Ready (vary x i) := by
    refine ⟨?_,fun v => Bool.noConfusion (t.symm.trans v)⟩
    rw [t,vary,Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false (by omega),Bool.xor_false]
    exact h.1.trans a
  refine ⟨z.at7.1,z.next,?_⟩
  rw [z.update]
  change (!mark (vary x i))=true
  rw [m];rfl

def site (i : Nat) : Int := 1+↑i

theorem valid.rejoin (p : valid x i) :
    let v := alter (site i) (row x)
    (gate true).fires (run v 7) ∧ run v 8=row (Quick.next (vary x i)) := by
  obtain ⟨d,r⟩ := p.alternate
  have g (n : Nat) (l : n≤8) : run (row (vary x i)) n=state n (sweep (vary x i) n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [run,ih (by omega),one,sweep]
      intro w
      rw [show n=7 by omega]
      exact d
  dsimp only
  rw [site,LampLoop.alter_row]
  change (gate true).fires (run (row (vary x i)) 7) ∧
    run (row (vary x i)) 8=row (Quick.next (vary x i))
  refine ⟨?_,g 8 (by decide)⟩
  rw [gate_iff,g _ (by decide),center,edge]
  have v : (Quick.next (vary x i)).testBit 0=true := r.2
  change (Watched.tick false (sweep (vary x i) 7)).testBit 0=true at v
  rw [Watched.tick_zero,localRule,d] at v
  simp at v
  exact ⟨rfl,d,v⟩

theorem valid.data (p : valid x i) (m : mark x=true) : 2≤i ∧ i≤4 := by
  have g := ((Bool.and_eq_true _ _).mp m).1
  rcases p.correct.2 with ⟨a,_⟩|⟨_,l,_,k⟩
  · rw [a] at g;contradiction
  exact ⟨l,Nat.le_of_lt_succ (k m)⟩

theorem valid.onRegister (p : valid x i) : site i=1 ↔ enable x=false := by
  unfold site
  rcases p.correct.2 with ⟨a,rfl⟩|⟨a,l,_⟩
  · rw [a];simp
  rw [a];simp;omega

theorem valid.nonregister (p : valid x i) : site i=1 ∨ 3≤site i ∧ site i≤9 := by
  have b := p.1
  unfold site
  rcases p.correct.2 with ⟨_,rfl⟩|⟨_,l,_⟩ <;> omega

theorem marked (h : Ready x) :
    literal.fires (row x) ↔ enable (Quick.next x)=false := by
  rw [LampRelay.decoded h,LampNand.zero_iff,h.update,nand,Bool.not_eq_false']
  rfl

/-- Two-site dependence across a second pass. The selected
destination is a data site decisive for that next literal. -/
theorem reject (p : valid x i) (q : valid (Quick.next x) j)
    (a : (Quick.next x).testBit j≠(Quick.next (vary x i)).testBit j)
    (e : literal.fires (row (Quick.next x))) :
    mark (Quick.next (vary x i))=false := by
  have h := p.correct.1
  have f := (LampRelay.decoded h.next).mp e
  obtain ⟨l,r⟩ := q.data ((LampNand.zero_iff _).mp f)
  apply Bool.eq_false_iff.mpr
  intro d
  have z := p.alternate.2.1
  have b := LampLoop.pair h.next f
  have c := LampLoop.pair z ((LampNand.zero_iff _).mpr d)
  apply a
  rcases (show j=2 ∨ j=3 ∨ j=4 by omega) with rfl|rfl|rfl
  · exact b.2.2.1.trans c.2.2.1.symm
  · exact b.2.2.2.1.trans c.2.2.2.1.symm
  exact b.2.2.2.2.trans c.2.2.2.2.symm

end Rule30.Quick.LampSpine
