import Rule30.BobbinBoardAge

/-! Every generated Bobbin word ends in zero. After any prior
append, the six-symbol bound improves to five on a positive path. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.BoardTail
open HiddenTile.Ivy.Fifo (Word line table tick takeOne)
open Rotor.Front.Pair.Compass.Queue.Binary (age body appended)
set_option Elab.async false
set_option maxRecDepth 12000

variable {t k : Nat} {w v : Word} {q : Digit}

def padded (v : Word) := v=[] ∨ ∃ x,v=x++[false]

theorem emitted (s : Digit) : birth s=(birth s).dropLast++[false] := by
  decide +revert

theorem suffix {b : Bool} (h : padded (b::v)) : padded v := by
  rcases h with e|⟨x,e⟩
  · contradiction
  cases x with
  | nil => exact Or.inl (List.cons.inj e).2
  | cons a x => exact Or.inr ⟨x,(List.cons.inj e).2⟩

theorem prior (w : Word) (t : Nat) :
    t+(line source w t).length≤w.length ∨ padded (line source w t) := by
  induction t with
  | zero => left;rw [Nat.zero_add];exact Nat.le_refl _
  | succ t ih =>
    rw [tick,show table source t=birth (phase t) from rfl]
    cases h : line source w t with
    | nil => exact Or.inr (Or.inl rfl)
    | cons b x =>
      rw [h,List.length_cons] at ih
      cases b
      · change t+1+x.length≤w.length ∨ padded x
        exact ih.imp (by omega) suffix
      right
      right
      exact ⟨x++(birth (phase t)).dropLast,by
        rw [takeOne,if_pos rfl,List.append_assoc,←emitted]⟩

theorem phaseTable (q r : Digit) :
    onlyThree (put q r) ↔ r=3 ∨ lastChance q r := by
  unfold onlyThree lastChance
  decide +revert

theorem allowed (e : line source w t=true::v) (h : onlyThree (read w (t+1)).ones) :
    phase t=3 ∨ lastChance (phase (t+1+v.length)) (phase t) := by
  rw [read,tick,e,takeOne,if_pos rfl,show table source t=birth (phase t) from rfl,
    scan.append,scan.write,one] at h
  apply (phaseTable ..).mp
  exact fun r l => h r (List.mem_append_right _ l)

theorem noFour (e : line source w t=true::v) (h : onlyThree (read w (t+1)).ones) :
    phase t≠4 := by
  have a := allowed e h
  intro f
  rw [f] at a
  simp [lastChance] at a

theorem doubled (e : line source w t=true::v) (h : onlyThree (read w (t+1)).ones)
    (b : w.length<t+(line source w t).length) :
    ∃ x,line source w (t+1)=x++[false,false] := by
  have a := (prior w t).resolve_left (Nat.not_le.mpr b)
  rw [e] at a
  rw [tick,e,takeOne,if_pos rfl,show table source t=birth (phase t) from rfl]
  have endBits (s : Digit) : s≠4 →
      birth s=[false] ∨ birth s=(birth s).take 3++[false,false] := by decide +revert
  rcases endBits _ (noFour e h) with p|p
  · rcases a with z|⟨x,z⟩
    · contradiction
    cases x with
    | nil => simp at z
    | cons a x =>
      obtain ⟨_,f⟩ := List.cons.inj z
      change v=x++[false] at f
      exact ⟨x,by rw [f,p,List.append_assoc];rfl⟩
  exact ⟨v++(birth (phase t)).take 3,by rw [List.append_assoc,←p]⟩

/-- Two highs cannot occupy adjacent sites on a phase-three-only tape. -/
theorem spaced (h : onlyThree (scan q v).ones) :
    3*(body v+1)+1≤5*2^v.length ∧ (q≠3 → 3*(body v+1)+2≤5*2^v.length) := by
  induction v generalizing q with
  | nil => exact ⟨by decide,fun _ => by decide⟩
  | cons b x ih =>
    rw [body,List.length_cons,Nat.pow_succ]
    cases b
    · have := (ih (q:=q+1) h).1
      rw [show false.toNat=0 from rfl]
      omega
    change onlyThree (q::(scan (q+1) x).ones) at h
    have e : q=3 := h q List.mem_cons_self
    have a := (ih (q:=q+1) (fun _ l => h _ (List.mem_cons_of_mem _ l))).2
      (by rw [e];decide)
    rw [show true.toNat=1 from rfl]
    exact ⟨by omega,fun l => (l e).elim⟩

theorem earlier (h : onlyThree (scan q v).ones) (b : ∃ x,v=x++[false,false])
    (l : 6≤v.length) : 26*(2*body v+5)≤2^(v.length+6) := by
  obtain ⟨x,rfl⟩ := b
  rw [scan.append] at h
  have s := (spaced (v:=x) (q:=q) (fun r p => h r (List.mem_append_left _ p))).1
  rw [List.length_append,show [false,false].length=2 from rfl] at l
  have g := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤x.length by omega)
  rw [appended,List.length_append,show [false,false].length=2 from rfl,
    show body [false,false]=3 from rfl,Nat.add_assoc,Nat.pow_add,show (2^(2+6):Nat)=256 from rfl]
  omega

theorem noMore (q : Digit) (v : Word) : (scan q v).ones.length≤v.length := by
  induction v generalizing q with
  | nil => exact Nat.le_refl _
  | cons b x ih =>
    have := ih (q+1)
    cases b <;> simp [scan,pre] <;> omega

theorem fiveOnly (e : line source w t=true::v) (b : w.length<t+(line source w t).length)
    (l : t+1≤k) (z : line source w k=[])
    (a : age k []<130*age (t+1) (line source w (t+1))) :
    onlyThree (read w (t+1)).ones ∧ (read w (t+1)).ones.length≤5 := by
  obtain ⟨h,_⟩ := quietTail l z a (afterWrite e)
  refine ⟨h,?_⟩
  have g := twoWaves l z
  have d := enough (read w (t+1)).write (read w (t+1)).ones
  have c : (read w (t+1)).ones.length≤(line source w (t+1)).length := noMore _ _
  by_cases r : 6≤(read w (t+1)).ones.length
  · have u := earlier h (doubled e h b) (Nat.le_trans r c)
    have := Nat.pow_le_pow_right (by decide : 0<2)
      (show (line source w (t+1)).length+6≤k-(t+1) by omega)
    have := costLimit l a
    omega
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.BoardTail
