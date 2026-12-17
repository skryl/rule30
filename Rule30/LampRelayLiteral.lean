import Rule30.LampRelayFresh

/-!
A single 23-cell word, read at every tick. The last five sites are
the enabled low-transfer instruction. A clock test on the same row
excludes all other stations, startup and all other phases.
-/
namespace Rule30.Quick.LampRelay

open LampNand (transferOf)
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

private def digit (i : Nat) :=
  if i<18 then wall 0 (17-i) else (19:Nat).testBit (i-18)

/-- In order of increasing site, 10111111011101010111001. -/
def literal : Detector where
  start := -17
  pattern := List.ofFn fun i : Fin 23 => digit i.val
  nonempty := by simp

theorem digits (u : Row) :
    literal.fires u ↔ ∀ i : Int, -17≤i → i≤5 → u i=digit (i+17).toNat := by
  simp only [Detector.fires,literal,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
  constructor
  · intro h i l r
    have z := h ⟨(i+17).toNat,by rw [List.length_ofFn];omega⟩
    simpa only [show (-17:Int)+↑(i+17).toNat=i by omega] using z
  intro h i
  have k : i.val<23 := by simpa only [List.length_ofFn] using i.isLt
  exact (h _ (by omega) (by omega)).trans
    (congrArg digit (show ((-17:Int)+↑i.val+17).toNat=i.val by omega))

theorem wallOf {u : Row} (e : literal.fires u) (i : Int) (l : -17≤i) (r : i≤0) :
    u i=wall 0 (-i).toNat := by
  rw [(digits u).mp e i l (by omega),digit,if_pos (by omega),
    show 17-(i+17).toNat=(-i).toNat by omega]

theorem guardedLiteral {p : Bool} {u : Row} (h : literal.fires (view p u)) : guard p u := by
  intro i l m
  have r := limits p
  have e := wallOf h (i-↑(station p)) (by omega) (by omega)
  rw [view,show ↑(station p)+(i-↑(station p))=i by omega,
    show -(i-↑(station p))=↑(station p)-i by omega] at e
  exact e

variable {x : Nat}

theorem decoded (h : Ready x) : literal.fires (row x) ↔ transferOf false x=true := by
  rw [digits]
  constructor
  · intro p
    have q : LampLoop.Pair x false := ⟨p 1 (by decide) (by decide),p 2 (by decide) (by decide),
      p 3 (by decide) (by decide),p 4 (by decide) (by decide),p 5 (by decide) (by decide)⟩
    exact q.transfers
  intro e i l r
  by_cases v : i≤0
  · rw [row,left _ _ v,digit,if_pos (by omega),show 17-(i+17).toNat=(-i).toNat by omega]
  obtain ⟨a,b,c,d,f⟩ := LampLoop.pair h e
  have m : i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases m with rfl|rfl|rfl|rfl|rfl
  · exact a
  · exact b
  · exact c
  · exact d
  · exact f

theorem timed (h : Ready x) (t : Nat) :
    literal.fires (run (row x) t) ↔ ∃ i, t=8*i ∧ transferOf false (word x i)=true := by
  constructor
  · intro e
    have d : ∀ i : Fin 8, (∀ j : Fin 8, wall i.val j.val=wall 0 j.val) → i.val=0 :=
      by decide +kernel
    have p := h.phase (t/8) (t%8) (by omega)
    rw [show 8*(t/8)+t%8=t by omega] at p
    have z : t%8=0 := by
      apply d ⟨t%8,by omega⟩
      intro j
      have a := wallOf e (-↑j.val) (by omega) (by omega)
      rw [p,left _ _ (by omega),show (- -↑j.val:Int).toNat=j.val by omega] at a
      exact a
    refine ⟨t/8,by omega,(decoded (h.stable _)).mp ?_⟩
    rw [←h.round,show 8*(t/8)=t by omega]
    exact e
  rintro ⟨i,rfl,g⟩
  rw [h.round,decoded (h.stable _)]
  exact g

variable (n : Nat) (g : Fin 16) (a b : Bool) (u : Nat)

theorem low (t : Nat) :
    literal.fires (run (input n g a b u) t) ↔ Program.value g a b=true ∧
      ∃ i, t=launch n+8*i ∧ transferOf false (word (memory n g a b u) i)=true := by
  rw [input,←shift]
  have h := ready n g a b u
  constructor
  · intro e
    have k := guardedLiteral e
    have l : launch n≤t := Nat.le_of_not_gt fun f => quiet n g a b u t f _ k
    let d := t-launch n
    have z : t=launch n+d := by unfold d;omega
    rw [z,run_add] at k
    have s := unique (by simpa using active n g a b u 0) h d k
    rw [s,z,active] at e
    obtain ⟨i,f,w⟩ := (timed h d).mp e
    exact ⟨(agrees g a b).mp s,i,by omega,w⟩
  rintro ⟨y,i,rfl,d⟩
  rw [(agrees g a b).mpr y,active,h.round,decoded (h.stable i)]
  exact d

theorem later (e : transferOf false (word (memory n g a b u) i)=true) : 0<i := by
  by_cases h : i=0
  · subst i
    have y := (entry n g a b u).2.2
    have z : (memory n g a b u).testBit 0=(memory n g a b u).testBit 2 :=
      y.1.trans y.2.symm
    obtain ⟨q,_,f,_⟩ := LampLoop.pair (ready n g a b u) e
    rw [q,f] at z
    contradiction
  omega

end Rule30.Quick.LampRelay
