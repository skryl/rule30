import Rule30.QuickStopFreeWaveReach

/-! Once the unmodified orbit reaches the end of a
three-trial cover, a diagnostic edit at that instant
has an exact response fixed by its operand. -/
namespace Rule30.Quick.Stop.Free.Port.Map.Wave

variable {x : Row} {k t tag : Nat}

private theorem equality {y : Row} {i : Fin (path tag t).size}
    (u : Upper y ((path tag t).width i.val) ((path tag t).get i.val))
    (g : tag=0 ∨ tag=44 ∨ tag=66) (l : t≤length tag) :
    hit y=testAt tag t i.val := by
  rw [hit,Ten.gate u (verify tag g ⟨t,by omega⟩ i).1,testAt]

private theorem move (a : Armed x) (u : (path tag 0).has x)
    (g : tag=0 ∨ tag=44 ∨ tag=66) (h : ∀ j<k,trial x j=false)
    (b : t≤11*k) (l : t≤length tag) : (path tag t).has (run x t) := by
  induction t with
  | zero => exact u
  | succ t ih =>
    obtain ⟨i,v⟩ := ih (by omega) (by omega)
    obtain ⟨_,r,_,_,w⟩ := verify tag g ⟨t,by omega⟩ i
    have y (e : t%11=0) : testAt tag t i.val=false := by
      rw [←equality (i:=i) v g (by omega)]
      have q := h (t/11) (by omega)
      rwa [trial,show 11*(t/11)=t by omega] at q
    obtain ⟨c,e⟩ := extend v r
    obtain ⟨f,d,m⟩ := w (show t<length tag by omega) y c
    have j := Ten.clock (a.visit (k:=t/11) (fun j s => h j (by omega)))
      (h _ (by omega)) (t:=t%11) (by omega)
    rw [←run_add,show 11*(t/11)+t%11=t by omega] at j
    have z := e.step
    rw [j] at z
    exact ⟨⟨_,f⟩,trim z d m⟩

theorem range (a : Primed x) (u : (path tag 0).has (Ten.change x))
    (g : tag=0 ∨ tag=44 ∨ tag=66) (h : Ten.quick x=true) :
    ∃ v,((tag=0 ∧ (v=44 ∨ v=66)) ∨ (tag≠0 ∧ v=tag)) ∧ Loss (Ten.change x) (v+10) := by
  obtain ⟨k,p,q⟩ := Ten.bounded a h
  have m : 11*k≤length tag := by
    apply Classical.byContradiction
    intro n
    obtain ⟨i,v⟩ := move (Ten.active a) u g p.2 (by omega) (Nat.le_refl _)
    have b := (verify tag g ⟨length tag,by omega⟩ i).2.2.2.1 rfl
    have e := (equality (i:=i) v g (Nat.le_refl _)).trans b
    have z : length tag=44 ∨ length tag=66 := by unfold length;split <;> omega
    have r := p.2 (length tag/11) (by omega)
    rw [trial,show 11*(length tag/11)=length tag by omega,e] at r
    contradiction
  obtain ⟨i,v⟩ := move (Ten.active a) u g p.2 (Nat.le_refl _) m
  have y : testAt tag (11*k) i.val=true := (equality (i:=i) v g m).symm.trans p.1
  have b := (verify tag g ⟨11*k,by omega⟩ i).2.2.1 (by dsimp;omega) y
  dsimp only at b
  exact ⟨11*k,by omega,Ten.sound a p⟩

theorem read (a : Primed x) (u : (path tag 0).has x) (g : tag=39 ∨ tag=125) :
    run x 9 20=decide (tag=125) := by
  obtain ⟨r,q⟩ := ninth tag g
  obtain ⟨i,v⟩ := follow r u (by decide : 9≤9)
    (fun t l => by rw [a.clock (by omega),Nat.mod_eq_of_lt (by omega)])
  obtain ⟨w,h⟩ := q i
  exact (v 19 w).trans h

end Rule30.Quick.Stop.Free.Port.Map.Wave
