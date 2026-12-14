import Rule30.RecurrentWrite

/-!
A single write can change every later circuit period. The proof checks
the entire returning 102-cell packet and left half-line, allowing the
same indefinite recurrence theorem to be used again.
-/
namespace Rule30.Recurrent
open Rule30.Packet Plan.Packed Routing Routing.Op Stride

def first (x : Row) : Row := fun i => run x 9 (i-6)

private theorem prior_ok {x : Row} (h : LeftEq x ground) (op : Bool) :
    LeftEq (first (probe op x)) ground := by
  have k := left h
  intro i hi
  rw [← k i hi,first,turn,show (13:Nat)=4+9 by decide,run_add x 4 9]
  apply light_cone
  intro j _ hj
  cases op
  · exact if_neg (show j ≠ 72 by omega)
  · change step (toggle (run x 3) 73) j = step (run x 3) j
    simp only [step,toggle,if_neg (show j-1 ≠ 73 by omega),
      if_neg (show j ≠ 73 by omega),if_neg (show j+1 ≠ 73 by omega)]

private def width (c : Bool) := if c then 103 else 105
private def startWord (c op : Bool) := edited (tape (word (phaseBit c))) 87 op

/-- The first three ticks leave 117 known sites. This saves two sites
compared to the ordinary light cone. -/
private theorem pre_ok (c : Bool) :
    let a := tape (word (phaseBit c))
    checkSteps (evolve a 3) 117 121 a [true] = true := by
  decide +revert +kernel

private theorem first_ok (c op : Bool) :
    checkSteps (evolve (startWord c op) 9) (width c) 115 (startWord c op)
      [true,true,true] = true := by
  decide +revert +kernel

private theorem first_word {x : Row} {c : Bool} (h : Ready x (phaseBit c)) (op : Bool) :
    Has (first (probe op x)) 0 (width c) (evolve (startWord c op) 9) := by
  have cmd : Has x (-19) 19 280326 := present.other h.base
  have full := cmd.append h.data
  have pre : Has (run x 3) (-16) 117 (evolve (tape (word (phaseBit c))) 3) :=
    sound full (pre_ok c)
  have test : Has (probe op x) (-15) 115 (startWord c op) := by
    cases op
    · exact changed (pre.after (m:=115) 1 (by decide)) 87
    · exact (changed pre 89).after 1 (by decide)
  have q := sound test (first_ok c op)
  intro i hi
  rw [q i hi,first,show elapsed [true,true,true] = 9 by decide]
  congr 1
  omega

theorem advance_first (s : Phase) (k : Nat) : advance s (k+1) = advance (s+1) k := by
  apply Fin.ext
  change (s.val+(k+1))%8 = ((s.val+1)%8+k)%8
  omega

theorem tap {x : Row} {s : Phase} (h : Has x 0 77 (word s)) : inputs x 0 = values s := by
  have e := h.after (m:=71) 3 (by decide)
  have ok (q : Phase) :
      let u := evolve (word q) 3
      (u.testBit 68,u.testBit 69,u.testBit 70) = values q := by decide +revert +kernel
  have v := ok s
  dsimp only at v
  rw [e 68 (by decide),e 69 (by decide),e 70 (by decide)] at v
  exact v

def verify (n a : Nat) (s : Phase) : List (Nat × String) → Bool
  | [] => decide (102 ≤ n) && agree 102 a (word s)
  | (m,ds)::rest =>
    let w := evolve (tape a) 13
    (decide (77 ≤ n) && agree 77 a (word s)) &&
    ((elapsed (parse ds) == 13) &&
    (checkSteps w m (19+n) (tape a) (parse ds) && verify m w (s+1) rest))

theorem traced {x : Row} {n a : Nat} {s : Phase} {p : List (Nat × String)}
    (h : LeftEq x ground) (f : Has x 0 n a) (ok : verify n a s p = true) :
    Ready (frame x p.length) (advance s p.length) ∧
    ∀ k : Nat, Has (frame x k) 0 77 (word (advance s k)) := by
  induction p generalizing x n a s with
  | nil =>
    rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
    have z : Ready x s := ⟨h,f.replace ok.1 ok.2⟩
    simp only [List.length_nil,frame_zero,advance_zero]
    exact ⟨z, fun k i hi => (z.after k).data i (by omega)⟩
  | cons pair rest ih =>
    obtain ⟨m,ds⟩ := pair
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
    obtain ⟨⟨cap,head⟩,dur,test,tail⟩ := ok
    have cur := f.replace cap head
    have nxt := transfer h f dur test
    obtain ⟨w,y⟩ := ih (left h) nxt tail
    have turn_frame : turn x = frame x 1 := by
      rw [show (1:Nat)=0+1 by rfl,frame_step,frame_zero]
    refine ⟨?_,?_⟩
    · rw [List.length_cons,advance_first,Nat.add_comm rest.length 1,frame_add,← turn_frame]
      exact w
    intro k
    cases k with
    | zero => rwa [advance_zero,frame_zero]
    | succ j =>
      rw [advance_first,Nat.add_comm j 1,frame_add,← turn_frame]
      exact y j

private def path (c op : Bool) : List (Nat × String) :=
  if c then if op then
    [(106,"33331"),(106,"33313"),(106,"33313"),(109,"33331"),(108,"33313"),
      (108,"33133"),(109,"13333"),(111,"33331"),(113,"33133"),(113,"33331"),
      (116,"33313"),(116,"33331"),(119,"33313"),(120,"33331"),(120,"33331"),
      (118,"33331"),(119,"13333"),(122,"33313"),(123,"31333")]
     else
    [(106,"33133"),(105,"31333"),(108,"31333"),(110,"33313"),(110,"33313"),
      (113,"33313"),(113,"33331"),(109,"33331"),(111,"13333"),(113,"13333"),
      (115,"31333"),(113,"33331"),(114,"31333"),(114,"33331"),(113,"33331"),
      (114,"33331"),(109,"33331"),(111,"33313"),(112,"33331")]

  else if op then
    [(104,"33331"),(102,"33331"),(104,"33313"),(104,"33313"),(108,"33331"),
      (111,"13333"),(112,"13333"),(109,"33331"),(109,"33313"),(110,"33133"),
      (108,"3311311"),(110,"31333"),(111,"33331"),(110,"33331"),(110,"1313131"),
      (108,"33331"),(110,"33313"),(112,"33313"),(112,"33331")]
     else
    [(103,"33331"),(103,"33331"),(103,"33133"),(103,"33133"),(103,"33331"),
      (103,"33331"),(105,"31333"),(105,"33331"),(107,"13333"),(107,"33313"),
      (106,"33313"),(104,"33313"),(99,"33331"),(98,"3131311"),(101,"33331"),
      (100,"33133"),(103,"33331"),(104,"33331"),(105,"33331")]


set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem restoring (c op : Bool) :
    let s := phaseBit (!c)+1
    verify (width c) (evolve (startWord c op) 9) s (path c op) = true ∧
    (path c op).length = 19 ∧ advance s 19 = phaseBit c := by
  decide +revert +kernel

/-- The complete prefix through site 76 follows the new phase. -/
theorem written_prefix {x : Row} {c : Bool} (h : Ready x (phaseBit c)) (op : Bool) (k : Nat) :
    Has (frame (first (probe op x)) k) 0 77 (word (advance (phaseBit (!c)) (k+1))) := by
  rw [advance_first]
  exact (traced (prior_ok h.base op) (first_word h op) (restoring c op).1).2 k

/-- The new phase appears on the very next read, including all reads
during the restoration of the full packet. -/
theorem written {x : Row} {c : Bool} (h : Ready x (phaseBit c)) (op : Bool) (k : Nat) :
    read (run (probe op x) (12+13*k)) (65-6*(k:Int)) =
      values (advance (phaseBit (!c)) (k+1)) := by
  have r := tap (written_prefix h op k)
  rw [read_frame,frame_zero,← read_frame (first (probe op x)) k] at r
  unfold first at r
  simp only [inputs,read,time,site,translate,← run_add] at r
  rw [show 9+(13*k+3)=12+13*k by omega,
      show 71-6*(k:Int)-6 = 65-6*k by omega,
      show 71-6*(k:Int)+1-6 = 65-6*k+1 by omega,
      show 71-6*(k:Int)+2-6 = 65-6*k+2 by omega] at r
  exact r

/-- A successful rewrite. After 20 visits the ordinary circuit has
advanced four phases modulo eight. The altered circuit is instead
back at the original phase. -/
theorem rewrite {x : Row} {c : Bool} (h : Ready x (phaseBit c)) (op : Bool) :
    Ready (fun i => run (probe op x) 256 (i-120)) (phaseBit c) := by
  obtain ⟨ok,len,fin⟩ := restoring c op
  have cut := (traced (prior_ok h.base op) (first_word h op) ok).1
  rw [len,fin] at cut
  have eq : frame (first (probe op x)) 19 = fun i => run (probe op x) 256 (i-120) := by
    funext i
    unfold frame first
    rw [translate,← run_add]
    congr 1
    omega
  rwa [eq] at cut

/-- On the comparison row every subsequent read gives the entire
opposite-phase triple and retains the complete legal interface. -/
theorem rewritten {x : Row} {c : Bool} (h : Ready x (phaseBit c)) (op : Bool) (k : Nat) :
    read (run (probe op x) (259+13*k)) (-49-6*(k:Int)) = inputs x k ∧
    read (run (probe op x) (259+13*k)) (-49-6*(k:Int)) ≠ inputs x (20+k) := by
  have q := (rewrite h op).visible k
  simp only [inputs,read,time,site,translate,← run_add] at q
  rw [show 256+(13*k+3)=259+13*k by omega,
      show 71-6*(k:Int)-120 = -49-6*k by omega,
      show 71-6*(k:Int)+1-120 = -49-6*k+1 by omega,
      show 71-6*(k:Int)+2-120 = -49-6*k+2 by omega] at q
  have eq : read (run (probe op x) (259+13*k)) (-49-6*(k:Int)) =
      values (advance (phaseBit c) k) := q
  rw [eq,h.visible,h.visible]
  have diff (s : Phase) : values s ≠ values (advance s 20) := by decide +revert +kernel
  have e : advance (phaseBit c) (20+k) = advance (advance (phaseBit c) k) 20 := by
    apply Fin.ext
    unfold advance
    simp only
    omega
  exact ⟨rfl,by rw [e]; exact diff _⟩

/-- The intervening shifts can also be tested independently, on the
ordinary orbit in phases 3 and 4. -/
theorem shift_c {x : Row} (h : Ready x 3) :
    run (toggle (run x 3) 73) 13 66 ≠ run x 16 66 := by
  have a := h.data.after (m:=96) 3 (by decide)
  have b := changed a 70
  have ne : (evolve (evolve (word 3) 3 ^^^ (1 <<< 70)) 13).testBit 50 ≠
      (evolve (evolve (word 3) 3) 13).testBit 50 := by decide +kernel
  rw [b.after (m:=70) 13 (by decide) 50 (by decide),
    a.after (m:=70) 13 (by decide) 50 (by decide),← run_add x] at ne
  exact ne

theorem shift_b {x : Row} (h : Ready x 4) :
    run (toggle (run x 3) 72) 13 65 ≠ run x 16 65 := by
  have a := h.data.after (m:=96) 3 (by decide)
  have b := changed a 69
  have ne : (evolve (evolve (word 4) 3 ^^^ (1 <<< 69)) 13).testBit 49 ≠
      (evolve (evolve (word 4) 3) 13).testBit 49 := by decide +kernel
  rw [b.after (m:=70) 13 (by decide) 49 (by decide),
    a.after (m:=70) 13 (by decide) 49 (by decide),← run_add x] at ne
  exact ne

end Rule30.Recurrent
