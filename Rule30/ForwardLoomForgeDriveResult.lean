import Rule30.ForwardLoomForgeDriveCover

/-! A fixed physical alarm for a marked write by a generated digit.
Every command after the first pass on live ordinary inputs is covered.
Continuing sweeps use different stations. This does not feed a record
back to the same bounded set of physical sites. -/
namespace Rule30.ForwardLoom.Forge.Drive

variable {w : Word} (q : Unmarked w)
include q

theorem detector (t : Nat) :
    let z := run (code.row w) t
    (alarm.fires z ↔ ∃i,w[i]?=some true ∧ t=period*(w.length+i)+67 ∧
        marked (epoch w (depth w 0 i+1))) ∧
    (valid.fires z ↔ ∃i,w[i]?=some true ∧ t=period*(w.length+i)+67 ∧
        emitted (epoch w (depth w 0 i+1))=[false,true]) := by
  have e : atPort (run (board w) t) 0=run (board w) t := by
    funext i
    simp [atPort,port]
  obtain ⟨a,b⟩ := lights q (↑(0:Nat)) t
  rw [arriving] at a b
  simp only [Int.natCast_zero,e,Nat.add_zero] at a b
  dsimp only
  rw [encoded,a,b]
  constructor
  · constructor
    · rintro ⟨⟨i,r,g⟩,h⟩
      exact ⟨i,g,r,by rw [marked,(pairCommands q (.inl rfl) g).2.2.2.1,h]⟩
    rintro ⟨i,g,r,h⟩
    rw [marked,(pairCommands q (.inl rfl) g).2.2.2.1] at h
    exact ⟨⟨i,r,g⟩,(List.cons.inj h).1⟩
  constructor
  · rintro ⟨⟨i,r,g⟩,h⟩
    exact ⟨i,g,r,by rw [(pairCommands q (.inl rfl) g).2.2.2.1,h]⟩
  rintro ⟨i,g,r,h⟩
  rw [(pairCommands q (.inl rfl) g).2.2.2.1] at h
  exact ⟨⟨i,r,g⟩,(List.cons.inj h).1⟩

theorem execution :
    (Halts CTS.next marked (start w) ↔ alarm.eventually (code.row w)) ∧
    (∀t p : Nat,inlet (run (board w) t) p≠[] ↔
      ∃i,t=period*(w.length+p+i)+16 ∧ w[i]?=some true) ∧
    (∀t p : Nat,Active (run (board w) t) p ↔
      ∃i,t=period*(w.length+p+i)+67 ∧ w[i]?=some true) ∧
    (∀j i,Admitted w j → i<w.length →
      let z := writeAt w j i
      let a := ↑(station w.length j)+(↑i : Int)
      (epoch w (depth w j i)).tape=fifo z w.length a i ∧
      (epoch w (depth w j (i+1))).tape=fifo z w.length a (i+1)) ∧
    (w.length%2=0 → 0<w.length → ∀j i,
      inlet (readAt w (j+1) i) (station w.length (j+1))=
        fresh (writeAt w j i) (station w.length j)) := by
  exact ⟨intrinsic w,admits q,fun t p => (ready q _ _).trans (arriving p t),
    fun _ _ => queueAt q,fun h l j i => (recurrence q h l j i).2⟩

end Rule30.ForwardLoom.Forge.Drive
