import Rule30.CompassShort

/-!
With the same continuation, replacing a sample by an inversion
changes exactly one cell on the entire line at that output time.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Wake.Write
open Motion (Tape)

variable {p q : Program} {n i : Nat} {u : Tape}

theorem history_same (s : Nat) (same : ∀ k<i, p k=q k) :
    history p s i=history q s i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [history,history,same i (by omega),ih (fun k hk => same _ (by omega))]

theorem build_equal (same : ∀ k, i≤k → k<i+n → p k=q k) :
    build p u i n=build q u i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [build,build,same i (by omega) (by omega),ih (fun k lo hi => same _ (by omega) (by omega))]

theorem current (p : Program) (w : Nat) (lt : i<n) :
    Active (p i) (contact false (build (padded p n) Schedule.bare (i+1) (bound n-(i+1))))
      (epoch (compile p n w) i) := by
  have le := (bounds n).1
  have h := (runFinite (padded p n) Schedule.bare (bound n) w i (by omega)).1
  rw [show bound n-i=bound n-(i+1)+1 by omega,build,padded,if_pos lt] at h
  exact h

theorem Active.unchanged {o o' : Command} {x y : Row} {s : Nat}
    (a : Active o (contact false u) x) (b : Active o' (contact false u) y)
    (f : Packed x 0 s) (g : Packed y 0 s)
    (mode : o.replace=o'.replace) (j : Int) (ne : j≠296) :
    run x 953 j=run y 953 j := by
  by_cases lo : j<296
  · have f := a.left (295-j).toNat
    have g := b.left (295-j).toNat
    rw [show (295:Int)-↑(295-j).toNat=j by omega] at f
    rw [show (295:Int)-↑(295-j).toNat=j by omega] at g
    exact f.trans g.symm
  have f := a.tag f (1681+j).toNat
  have g := b.tag g (1681+j).toNat
  rw [show (-1681:Int)+↑(1681+j).toNat=j by omega,Command.tag_bit,
    if_neg (by omega),mode] at f
  rw [show (-1681:Int)+↑(1681+j).toNat=j by omega,Command.tag_bit,if_neg (by omega)] at g
  exact f.trans g.symm

theorem identical (w : Nat) (lt : i<n) (same : ∀ k<n, k≠i → p k=q k)
    (mode : (p i).replace=(q i).replace) :
    let t := 2634*i+953
    ∀ j : Int, j≠296 → run (compile p n w) t j=run (compile q n w) t j := by
  have a := current p w lt
  have b := current q w lt
  have prev := history_same (p:=p) (q:=q) (i:=i) (startWord w)
    (fun k hk => same _ (by omega) (by omega))
  have later : build (padded p n) Schedule.bare (i+1) (bound n-(i+1))=
      build (padded q n) Schedule.bare (i+1) (bound n-(i+1)) := by
    apply build_equal
    intro k lo hi
    unfold padded
    split
    · exact same _ (by omega) (by omega)
    rfl
  dsimp only
  intro j ne
  rw [run_add,run_add]
  rw [later] at a
  have f := (active p w lt).2
  rw [prev] at f
  exact a.unchanged b f (active q w lt).2 mode j ne

theorem sameShort (w : Nat) (lt : i<n) (same : ∀ k<n, k≠i → p k=q k)
    (mode : (p i).replace=(q i).replace) :
    let t := 2634*i+953
    ∀ j : Int, j≠296 → run (short p n w) t j=run (short q n w) t j := by
  obtain ⟨a,f⟩ := runFinite p (finish n) n w i (by omega)
  obtain ⟨b,g⟩ := runFinite q (finish n) n w i (by omega)
  have later : build p (finish n) (i+1) (n-(i+1))=build q (finish n) (i+1) (n-(i+1)) :=
    build_equal (fun k lo hi => same _ (by omega) (by omega))
  rw [show n-i=n-(i+1)+1 by omega,build,later] at a
  rw [show n-i=n-(i+1)+1 by omega,build] at b
  rw [history_same (p:=p) (q:=q) (i:=i) _ (fun k hk => same _ (by omega) (by omega))] at f
  dsimp only
  intro j ne
  rw [run_add,run_add]
  exact Active.unchanged (o:=p i) (o':=q i) (u:=build q (finish n) (i+1) (n-(i+1))) a b f g mode j ne

theorem toggle (w : Nat) (lt : i<n) (same : ∀ k<n, k≠i → p k=q k)
    (a : p i=sample) (b : q i=invert) :
    let t := 2634*i+953
    let x := run (compile p n w) t
    run (compile q n w) t=applyBit x 296 (!(x 296)) := by
  dsimp only
  funext j
  unfold applyBit
  split
  · rename_i eq
    subst j
    rw [(active p w lt).observe.2.2.2.2.2.1,(active q w lt).observe.2.2.2.2.2.1,
      answer,answer,a,b,history_same (p:=p) (q:=q) (i:=i) _ (fun k hk => same _ (by omega) (by omega))]
    simp [sample,invert,Command.value,Command.result]
  exact (identical w lt same (by rw [a,b];rfl) _ (by assumption)).symm

theorem toggleShort (w : Nat) (lt : i<n) (same : ∀ k<n, k≠i → p k=q k)
    (a : p i=sample) (b : q i=invert) :
    let t := 2634*i+953
    let x := run (short p n w) t
    run (short q n w) t=applyBit x 296 (!(x 296)) := by
  dsimp only
  funext j
  unfold applyBit
  split
  · rename_i eq
    subst j
    rw [(short_active p w lt).observe.2.2.2.2.2.1,(short_active q w lt).observe.2.2.2.2.2.1,
      answer,answer,a,b,history_same (p:=p) (q:=q) (i:=i) _ (fun k hk => same _ (by omega) (by omega))]
    simp [sample,invert,Command.value,Command.result]
  exact (sameShort w lt same (by rw [a,b];rfl) _ (by assumption)).symm

end Rule30.Rotor.Front.Pair.Compass.Port.Wake.Write
