import Rule30.CompassBellApertureSevenWellTimeline

/-!
Every active probe comes from an appended bit. The clock
forces a lower bound on each visit's binary waiting time.
-/
namespace Rule30.Watched.Control.Seven.Edge.Well
open Tag Token

variable {P : Profile} {σ : Engine P} {i : Nat}

theorem skip {a b : Nat} (h : (scanner σ).slot a=(scanner σ).slot b) (j : Nat) :
    (scanner σ).slot (a+j)=(scanner σ).slot (b+j) := by
  let t := scanner σ
  have e : a%t.size=b%t.size := congrArg Fin.val h
  apply Fin.ext
  change (a+j)%t.size=(b+j)%t.size
  rw [←Nat.mod_add_mod a,e,Nat.mod_add_mod]

theorem original (p : Phase) (xs : Tape) (b : Bool) (u : ticket b∉xs)
    (h : ((scanner σ).encode xs)[i]?=some true) :
    (scanner σ).slot ((scanner σ).boundary p+i)≠port σ b := by
  let t := scanner σ
  induction xs generalizing i p with
  | nil => simp [Table.encode] at h
  | cons a xs ih =>
    change (t.token a++t.encode xs)[i]?=some true at h
    have l : (t.token a).length=t.width a := by
      simp only [Table.token,List.length_append,List.length_replicate,List.length_cons]
      have := t.spacing a
      omega
    by_cases f : i<(t.token a).length
    · rw [List.getElem?_append_left f,Table.token] at h
      have k : i=t.addr a := by
        by_cases v : i<t.addr a
        · rw [List.getElem?_append_left (by simpa using v),List.getElem?_replicate,if_pos v] at h
          contradiction
        rw [List.getElem?_append_right (by simp;omega),List.length_replicate] at h
        by_cases m : i=t.addr a
        · exact m
        obtain ⟨j,e⟩ : ∃ j,i-t.addr a=j+1 := ⟨i-t.addr a-1,by omega⟩
        rw [e,List.getElem?_cons_succ,List.getElem?_replicate] at h
        split at h <;> contradiction
      subst i
      intro e
      have z := (t.decode p a).2
      rw [show t.slot (t.position p a)=t.slot (t.position 0 (ticket b)) from e,
        (t.decode 0 _).2] at z
      exact u (by rw [z];simp)
    rw [List.getElem?_append_right (by omega),l] at h
    have z := ih (p+t.delta a) (by simp at u;exact u.2) h
    change t.slot (t.boundary p+i)≠_
    rw [show t.boundary p+i=t.boundary p+t.width a+(i-t.width a) by omega,
      skip (t.fresh p a)]
    exact z

theorem unused (k m : Nat) (t : Time) (l : Scan.Line) (b : Bool) : ticket b∉board k m t l := by
  have miss (n : Nat) (a : Nat → Token) (h : ∀ i,a i≠ticket b) : ticket b∉cells n a := by
    induction n with
    | zero => simp [cells,parts]
    | succ n ih =>
      rw [longer]
      simp [ih,Ne.symm (h n)]
  unfold board first
  simp only [List.mem_append,List.mem_singleton,not_or]
  exact ⟨⟨⟨miss _ _ (by simp),by simp⟩,miss _ _ (by simp)⟩,by simp⟩

theorem carried (d : Spring.Controls) (a : Tape) (l : i≤((scanner σ).encode a).length) :
    let y := play σ d ((scanner σ).state 0 a) i
    y.phase=(scanner σ).slot i ∧ ∃ z,y.tape=((scanner σ).encode a).drop i++z := by
  let w := (scanner σ).encode a
  change i≤w.length at l
  induction i with
  | zero =>
    dsimp only [play,Table.state,Table.raw]
    exact ⟨rfl,[],by simp⟩
  | succ i ih =>
    obtain ⟨p,z,h⟩ := ih (by omega)
    have u : w.drop i≠[] := by
      intro e
      have := congrArg List.length e
      rw [List.length_drop,List.length_nil] at this
      omega
    obtain ⟨b,q,r⟩ := List.exists_cons_of_ne_nil u
    have k : w.drop (i+1)=q := by rw [←List.drop_drop,r];rfl
    change _=w.drop i++z at h
    rw [r,List.cons_append] at h
    dsimp only [play]
    have next : (((scanner σ).slot i).val+1)%(scanner σ).program.size=
        ((scanner σ).slot (i+1)).val := Nat.mod_add_mod _ _ _
    rw [choose]
    split
    · simp only [p,h,List.tail_cons,List.append_assoc]
      exact ⟨Fin.ext next,_,by rw [←show w=(scanner σ).encode a by rfl,k]⟩
    rw [CTS.next,h]
    simp only [p]
    refine ⟨Fin.ext next,?_⟩
    rw [←show w=(scanner σ).encode a by rfl,k]
    split
    · rw [List.append_assoc];exact ⟨_,rfl⟩
    exact ⟨_,rfl⟩

theorem produced {d : Spring.Controls} {b : Bool} {a : Tape} (u : ticket b∉a)
    (h : Fires σ b (play σ d ((scanner σ).state 0 a) i)) : ((scanner σ).encode a).length≤i := by
  apply Nat.le_of_not_gt
  intro l
  obtain ⟨p,z,v⟩ := carried d a (Nat.le_of_lt l)
  have q := h.2.1
  rw [v,List.head?_eq_getElem?,List.getElem?_append_left (by rw [List.length_drop];omega),
    List.getElem?_drop,Nat.add_zero] at q
  exact original (σ:=σ) 0 _ b u q (by
    rw [show (scanner σ).boundary 0=0 by rfl,Nat.zero_add,←p,h.1])

theorem generated {σ : Scheme} {d : Spring.Controls} {a b : Bool}
    (h : Fires σ b (play σ d (initial σ a) i)) : (tape σ a).length≤i := by
  rw [initial,tape,←Table.initial] at h
  exact produced (unused _ _ _ _ _) h

open Spring (unedited)

theorem playNext (a : Config σ) (j : Nat → Nat) :
    play σ (signal j unedited) a=iterateSource CTS.next a := by
  have next (n : Nat) (x : Config σ) :
      iterateSource CTS.next x (n+1)=CTS.next (iterateSource CTS.next x n) := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => exact ih (CTS.next x)
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [play,choose,next,ih]
    simp [signal,unedited]

theorem initialLength (σ : Engine P) (k m : Nat) (t : Time) (l : Scan.Line) :
    2^k ≤ ((scanner σ).encode (board k m t l)).length := by
  let a := scanner σ
  have count (xs : Tape) : xs.length≤(a.encode xs).length := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons b xs ih =>
      change (_::_).length≤(a.token b++a.encode xs).length
      rw [List.length_cons,List.length_append]
      have p : 0<(a.token b).length := by simp [Table.token];omega
      omega
  have z (n : Nat) (f : Nat → Token) : (cells n f).length=n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [longer,List.length_append,ih];rfl
  refine Nat.le_trans ?_ (count _)
  simp only [board,first,List.length_append,z,Scan.period]
  omega

theorem Linked.wait {σ : Scheme} {s : Row} {a c : Config σ} {age : Nat} {b e : Bool}
    (h : Linked σ age b s a) (u : Visit σ b e a c) : 2^age≤u.lead := by
  obtain ⟨x,_,_,k,r,n,p,d,_,_,_,rfl⟩ := h
  have t := u.trigger
  have a0 := u.before.arrive 0
  rw [Nat.add_zero u.lead,iterateSource] at a0
  rw [←a0,←playNext _ (fun _ => 0)] at t
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) d)
    (Nat.le_trans (initialLength σ _ _ _ _) (produced (unused _ _ _ _ _) t))

end Rule30.Watched.Control.Seven.Edge.Well
