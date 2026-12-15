import Rule30.QuickIslandsRingFamily

/-! One active write enables an infinite positive run after
arbitrarily many misses. Changing only its new result at site
seven suppresses every future alarm. -/
namespace Rule30.Quick.Islands.Ring.Tag

private theorem last_one (n : Nat) :
    bit (sample n false) (6*n)=true ∧
    ∀ i,6*n<i → bit (sample n false) i=false := by
  induction n with
  | zero =>
    refine ⟨rfl,?_⟩
    intro i l
    by_cases b : i<6
    · have y : ∀ j : Fin 6,0<j.val → bit (sample 0 false) j.val=false := by decide +kernel
      exact y ⟨i,b⟩ l
    rw [bit,List.getElem?_eq_none (by change 6≤i;omega)]
    rfl
  | succ n ih =>
    have q (i : Nat) (h : 6≤i) : bit (sample (n+1) false) i=bit (sample n false) (i-6) := by
      rw [sample,bit,List.getElem?_append_right (show (packet true).length≤i from h)]
      rfl
    exact ⟨by rw [q _ (by omega),show 6*(n+1)-6=6*n by omega,ih.1],
      fun i l => by rw [q _ (by omega),ih.2 _ (by omega)]⟩

private theorem muted (w : Tape) (j k : Nat) (h : ∀ i,j≤i → bit w i=false) :
    batch w (j+k)=batch w j++List.replicate (3*k) blank := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [←Nat.add_assoc,batch,ih,List.append_assoc,Nat.mul_succ,←List.replicate_append_replicate]
    have y := h (j+k) (by omega)
    simp only [group,pre,post,active,y,Bool.and_false,Bool.false_and]
    rfl

private theorem calm {x : Row} (m : Nat)
    (h : armed (List.replicate m blank) false x) (t : Nat) : ¬watch.fires (run x t) := by
  rw [Ring.exact h]
  clear h
  induction m generalizing t with
  | zero => simp [event]
  | succ m ih =>
    rw [List.replicate_succ,event]
    split
    · simp
    exact ih _

def changeAt (n : Nat) := ready (sample n false)+720*(6*n)+480+60

theorem last_write (n : Nat) :
    armed (toggle true::List.replicate 15 blank) false
      (run (start (sample n false)) (ready (sample n false)+720*(6*n)+480)) := by
  let w := sample n false
  let i := 6*n
  have l : w.length=i+6 := by rw [(profile _ _).1];unfold i;omega
  have a : i<w.length := by omega
  have e := last_one n
  have c : active w i=true := by
    rw [active,e.1,l] <;> simp [show (i+6)%3=0 by unfold i;omega]
  have m : pre w i=false := by simp [pre,show i%6≠1 by unfold i;omega]
  have u : post w i=true := by simp [post,c,show i%6=0 by unfold i;omega]
  have d : parity w i=false := by
    apply Bool.eq_false_iff.mpr
    intro b
    exact (no_initial n false i).2 ((branch a).mp ⟨c,by rw [operand,b,m];rfl⟩)
  have z := muted w (i+1) 5 (fun j h => e.2 j h)
  have f : body w=batch w i++(group w i++List.replicate 15 blank) := by
    rw [body,l,show i+6=i+1+5 by omega,z,batch,List.append_assoc]
  have h := loaded_data w
  rw [f] at h
  have g := carry (p:=batch w i) h
  rw [current _ _ (by omega),d,batch_length,group,List.cons_append,List.cons_append,
    List.cons_append,List.nil_append,c,m,u,show 240*(3*i)=720*i by omega] at g
  have q := (execute (execute g).1).1
  rw [←run_add,←run_add,←run_add,show ready w+(720*i+(240+240))=ready w+720*i+480 by omega] at q
  exact q

theorem suppress (n : Nat) :
    let x := start (sample n false)
    let t := changeAt n
    run x t 7=true ∧ Silent x t ∧
      ∀ r,¬watch.fires (run (flip (run x t)) r) := by
  have a := last_write n
  have g := (execute a).2.2
  rw [←run_add] at g
  refine ⟨g,?_,?_⟩
  · intro t h y
    obtain ⟨r,z,e⟩ := ((all_reports _ _ _).mp y).2
    have q := (profile n false).1
    unfold changeAt at h;unfold cutoff at e;omega
  intro r
  obtain ⟨s,p⟩ := edit a rfl
  rw [←run_add] at s p
  by_cases b : r<180
  · exact s _ b
  have z := calm 15 p (r-180)
  rw [←run_add,Nat.add_sub_of_le (by omega)] at z
  exact z

theorem late {w : Tape} (h : ¬Steady w) (a b : Bool) (k t : Nat) :
    let x := run (start w) (cutoff w+ask k)
    watch.fires (run (Ring.pair a b x) t) ↔ a≠b ∧ (t%17=5 ∨ t%17=12) := by
  have z := steady_state w
  rw [Bool.eq_false_iff.mpr (mt (finish w).mp h)] at z
  dsimp only
  rw [run_add]
  exact compare_forever z _ _ _ _

end Rule30.Quick.Islands.Ring.Tag
