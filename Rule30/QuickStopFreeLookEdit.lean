import Rule30.QuickStopFreeLookAlarm

/-! At a flagged trial, the aligned triple 001 is essential.
Any other assignment to sites 27, 28 and 29 cancels the launch
one trial later. The current trial remains a miss. -/
namespace Rule30.Quick.Stop.Free.Port.Look

def put (x : Row) (q : Fin 8) : Row :=
  fun i => if 27≤i ∧ i≤29 then q.val.testBit (i-27).toNat else x i

variable {x : Row} {t : Nat} {q : Fin 8}

theorem outside (x : Row) (q : Fin 8) {i : Int} (l : i<27 ∨ 29<i) :
    put x q i=x i := by rw [put,if_neg (by omega)]

theorem inside (x : Row) (q : Fin 8) (i : Nat) (l : i<3) :
    put x q (27+↑i)=q.val.testBit i := by
  rw [put,if_pos (by omega),show ((27:Int)+↑i-27).toNat=i by omega]

theorem kept (h : sign x=true) : put x ⟨4,by decide⟩=x := by
  simp [sign] at h
  funext i
  by_cases v : i<27 ∨ 29<i
  · exact outside _ _ v
  rcases (by omega : i=27 ∨ i=28 ∨ i=29) with rfl|rfl|rfl
  · exact h.1.1.2.symm
  · exact h.1.2.symm
  exact h.2.symm

theorem primed (a : Primed x) (q : Fin 8) : Primed (put x q) := by
  refine ⟨fun i => by rw [outside _ _ (by omega),a.1],?_⟩
  rw [←a.2]
  apply Twenty.equal_mod
  intro j l
  rw [low_bit _ (by omega),low_bit _ (by omega),move,move,outside _ _ (by omega)]

theorem pieces (x : Row) (q : Fin 8) :
    word (put x q)%64=word x%64 ∧ word (put x q)/64=q.val := by
  constructor
  · apply Twenty.equal_mod (n:=6)
    intro j l
    rw [read _ (by omega),read _ (by omega),outside _ _ (by omega)]
  have y := small (put x q)
  apply Fresh.equal_bits (n:=3) (by omega) q.isLt
  intro i l
  rw [show 64=2^6 by decide,Nat.testBit_div_two_pow,read _ (by omega)]
  rw [←inside x q i l]
  congr 1;omega

theorem cancel (a : Primed x) (e : word x=271 ∨ word x=319) (m : q.val≠4) :
    issued (put x q) 0=false ∧ issued (put x q) 1=false := by
  obtain ⟨u,v⟩ := pieces x q
  have w : word (put x q)%64=15 ∨ word (put x q)%64=63 := by omega
  have g : delay (put x q)=0 := by
    have table : ∀ i : Fin 512,i.val%64=15 ∨ i.val%64=63 → choose (i.val%128)=0 :=
      by decide +kernel
    rw [delay,←low]
    exact table ⟨_,small _⟩ w
  refine ⟨decide_eq_false (fun h => h g),?_⟩
  apply decide_eq_false
  intro b
  have z : choose (word (run (put x q) 11)%128)≠0 := by rw [low];exact b
  have r := prior (primed a q) g (spread ((edits ⟨_,small _⟩).2 z))
  have k := spread ((edits ⟨_,small _⟩).1 w (by dsimp;omega))
  have y := congrArg (fun n : Nat => n.testBit (index (put x q))) veto
  dsimp only at y
  rw [Nat.testBit_and,k,r,Nat.zero_testBit] at y
  contradiction

private theorem calm (a : Primed x) (u : issued x 0=false) (v : issued x 1=false)
    (l : t<54) : run x t 3=idle t := by
  by_cases h : ∃ j,issued x j=true
  · obtain ⟨j,f⟩ := earliest h
    have e : 2≤j := by
      by_cases r : j=0
      · rw [←r,f.1] at u;contradiction
      by_cases s : j=1
      · rw [←s,f.1] at v;contradiction
      omega
    have r := duration_two f
    exact (a.break_at f).1 _ (by omega)
  exact a.running (k:=t+1)
    (fun i _ => Bool.eq_false_iff.mpr (fun y => h ⟨_,y⟩)) (by omega)

theorem vetoed (a : Primed x) (h : flag x t) (m : q.val≠4) :
    let y := put (run x t) q
    issued y 0=false ∧ issued y 1=false ∧ ∀ u<54,run y u 3=idle u := by
  obtain ⟨e,_,_,w⟩ := states a h
  obtain ⟨r,s⟩ := cancel e w m
  exact ⟨r,s,fun _ l => calm (primed e q) r s l⟩

theorem truth (a : Primed x) (h : flag x t) (q : Fin 8) :
    run (put (run x t) q) 43 3=decide (q.val=4) := by
  by_cases m : q.val=4
  · rw [show q=⟨4,by decide⟩ from Fin.ext m,kept h.2,←run_add,decide_eq_true rfl]
    exact ((alarm a).mp h).2.2.2.2.2.2
  rw [decide_eq_false m,(vetoed a h m).2.2 43 (by decide)]
  decide

end Rule30.Quick.Stop.Free.Port.Look
