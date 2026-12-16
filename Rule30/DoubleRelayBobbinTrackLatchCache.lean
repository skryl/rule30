import Rule30.DoubleRelayBobbinTrackLatchParse
import Rule30.DoubleRelayBobbinTrackLatchSparse

/-! A single retained launch date suffices. Replace it exactly when
the parser succeeds, even when the decoded tape is too long to accept.
After lock, every twenty retained intervals contain a successful test. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Interval.Cache
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

def held (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | i+1 =>
    let x := held f i
    if (decode (f (i+1)-x)).isSome then f (i+1) else x

def hits (f : Nat → Nat) (i : Nat) :=
  ((decode (f (i+1)-held f i)).map test).getD false

theorem short (u : Word) : test (u.take 20)=true ↔ terminal u := by
  by_cases d : u.length<20
  · rw [List.take_of_length_le (by omega : u.length≤20)]
    simp only [test,decide_eq_true_eq,terminal]
  simp [test,List.length_take,Nat.min_eq_left (by omega : 20≤u.length),terminal,d]

variable {p : CTS.Program} {w : Word} {r : Nat → Nat} {i j : Nat}

theorem packet (live : ∀i,line p w i≠[]) (b : ∀i,r i<r (i+1)) (a e : Nat) (d : j≤i) :
    decode (received p w r a e (i+1)-received p w r a e j) =
      if r j+20≤r (i+1) then some ((line p w (r j)).take 20) else none := by
  obtain ⟨u,h⟩ := Nat.exists_eq_add_of_le (Nat.le_succ_of_le d)
  have c := Nat.lt_of_le_of_lt (Missing.ordered b _ _ d) (b i)
  have f := interval p w b a e j u
  rw [←h] at f
  rw [f,decoded_prefix live c e]

theorem bound (live : ∀i,line p w i≠[]) (b : ∀i,r i<r (i+1)) (a e i : Nat) :
    ∃j,j≤i ∧ r i<r j+20 ∧ held (received p w r a e) i=received p w r a e j := by
  induction i with
  | zero => exact ⟨0,Nat.le_refl _,by omega,rfl⟩
  | succ i ih =>
    obtain ⟨j,d,_,u⟩ := ih
    rw [held,u,packet live b a e d]
    split
    · exact ⟨i+1,Nat.le_refl _,by omega,rfl⟩
    · exact ⟨j,by omega,by omega,rfl⟩

variable {P v : Word} {H : Prop}

theorem sound (h : Emitter P v H) (b : ∀i,r i<r (i+1)) (a e i : Nat)
    (d : hits (received (table P) (Weave.input v) r a e) i=true) : H := by
  have live : ∀i,line (table P) (Weave.input v) i≠[] := h.ongoing
  obtain ⟨j,y,_,u⟩ := bound live b a e i
  rw [hits,u,packet live b a e y] at d
  split at d
  · exact small h _ ((short _).mp d)
  contradiction

theorem progress (live : ∀i,line p w i≠[]) (b : ∀i,r i<r (i+1)) (a e : Nat)
    (d : j≤i) (u : held (received p w r a e) i=received p w r a e j)
    (x : terminal (line p w (r j))) :
    ∃k,i≤k ∧ k<i+20 ∧ hits (received p w r a e) k=true := by
  apply Classical.byContradiction
  intro no
  have f : ∀z,z≤20 → held (received p w r a e) (i+z)=received p w r a e j ∧
      (z=0 ∨ r (i+z)<r j+20) := by
    intro z
    induction z with
    | zero => exact fun _ => ⟨u,Or.inl rfl⟩
    | succ z ih =>
      intro m
      have y := (ih (by omega)).1
      have s := packet live b a e (by omega : j≤i+z)
      by_cases t : r j+20≤r (i+z+1)
      · apply False.elim
        apply no
        refine ⟨i+z,by omega,by omega,?_⟩
        rw [hits,y,s,if_pos t]
        exact (short _).mpr x
      refine ⟨?_,Or.inr (Nat.lt_of_not_ge t)⟩
      rw [←Nat.add_assoc,held,y,s,if_neg t]
      rfl
  have z := (f 20 (by decide)).2
  have m := grows b i 20
  have g := Missing.ordered b _ _ d
  omega

theorem windows (h : Emitter P v H) (b : ∀i,r i<r (i+1)) (a e : Nat) (x : H) :
    ∃n,∀i,n≤i → ∃k,i≤k ∧ k<i+20 ∧
      hits (received (table P) (Weave.input v) r a e) k=true := by
  have live : ∀i,line (table P) (Weave.input v) i≠[] := h.ongoing
  obtain ⟨n,y⟩ := eventual h x
  refine ⟨n+19,?_⟩
  intro i m
  obtain ⟨j,d,z,u⟩ := bound live b a e i
  have g := grows b 0 i
  rw [Nat.zero_add] at g
  exact progress live b a e d u (y _ (by omega))

theorem detects (h : Emitter P v H) (b : ∀i,r i<r (i+1)) (a e n : Nat) :
    (∃i,n≤i ∧ hits (received (table P) (Weave.input v) r a e) i=true) ↔ H := by
  constructor
  · rintro ⟨i,_,g⟩
    exact sound h b a e i g
  intro x
  obtain ⟨z,f⟩ := windows h b a e x
  obtain ⟨k,u,_,g⟩ := f (z+n) (by omega)
  exact ⟨k,by omega,g⟩

end Rule30.DoubleRelay.Bobbin.Track.Latch.Interval.Cache
