import Rule30.WatchVaultTransfer

/-!
The stored value is at payload bit 46, outside both registers.
All stored words have the same low 42 bits. During each waiting
period the registers perform two full cycles of addition with carry.
-/
namespace Rule30.Watched.Control.Motion.Vault

open Store FeedRail

theorem Effect.thenDo {p q r : Pattern} {u v : Program}
    (a : Effect p q u) (b : Effect q r v) : Effect p r (u++v) := by
  intro x h
  obtain ⟨c,d⟩ := a h
  obtain ⟨e,f⟩ := b d
  obtain ⟨_,_,_,i,j⟩ := join u v (fun _ => false) x
  rw [i,j,c,e]
  exact ⟨rfl,f⟩

theorem Effect.skip (p : Pattern) : Effect p p [] := fun h => ⟨rfl,h⟩

theorem Pattern.front {x : Nat} {p : Pattern} {i : Duet.State} (h : p.has x)
    (a : 42≤p.size) (b : p.bits%2^42=Duet.word i) : Duet.Holds x i := by
  rw [Duet.Holds,←b,←h,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ a)]

theorem Slot.front (s : Slot) {x : Nat} (h : s.pattern.has x) : Duet.Holds x 2 := by
  apply Pattern.front h
  · cases s <;> decide
  · cases s <;> decide

theorem Slot.value (s : Slot) {x : Nat} (h : s.pattern.has x) : x.testBit 46=s.bit := by
  rw [Match.same h 46 (by cases s <;> decide)]
  cases s <;> decide

theorem View.front (v : View) {x : Nat} (h : v.pattern.has x) :
    Duet.Holds x (viewNumber v.bit) := by
  apply Pattern.front h
  · cases v <;> decide
  · cases v <;> decide

theorem Slot.stored (s : Slot) {x : Nat} (h : s.pattern.has x) (p : Rail) :
    build p x 4=false ∧ build p x 36=true ∧ build p x 47=s.bit :=
  ⟨(s.front h).cells.1,(s.front h).cells.2,s.value h⟩

theorem View.shown (v : View) {x : Nat} (h : v.pattern.has x) (p : Rail) :
    build p x 4=true ∧ build p x 36=v.bit := by
  obtain ⟨a,b⟩ := Duet.entry (v.front h) p
  cases v <;> exact ⟨a,b⟩

theorem measured {x : Nat} {b : Bool} (h : Duet.Holds x (answer b)) (p : Rail) :
    build p x 4=false ∧ build p x 36=b := by
  obtain ⟨a,c⟩ := Duet.entry h p
  cases b <;> exact ⟨a,c⟩

def initial (v : Bool) := if v then Slot.changed else Slot.zero
def encode (v : Bool) (extra : Nat) :=
  (initial v).pattern.bits + 2^74*extra

theorem encoded (v : Bool) (extra : Nat) :
    (initial v).pattern.has (encode v extra) ∧ (initial v).bit=v := by
  unfold Pattern.has encode
  have h : (initial v).pattern.size=74 := by cases v <;> decide
  rw [h,Nat.add_mul_mod_self_left]
  cases v <;> decide

def rotate : Nat → Duet.State → Duet.State
  | 0,i => i
  | n+1,i => rotate n (Duet.act .turn i)

theorem plus (u v : Program) :
    width (u++v)=width u+width v ∧ time (u++v)=time u+time v :=
  let h := join u v (fun _ => false) 0
  ⟨h.1,h.2.1⟩

theorem turns_add (m n : Nat) : turns (m+n)=turns m++turns n := by
  induction m with
  | zero => simp [turns]
  | succ m ih => rw [Nat.succ_add,turns,turns,ih,List.append_assoc]

theorem turns_size (n : Nat) : width (turns n)=12*n ∧ time (turns n)=30*n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have a : width (Duet.packet .turn)=12 ∧ time (Duet.packet .turn)=30 := by decide +kernel
    rw [turns,(plus _ _).1,(plus _ _).2,a.1,a.2,ih.1,ih.2]
    omega

theorem rolling {x : Nat} {i : Duet.State} (h : Duet.Holds x i) (n : Nat) :
    legal (turns n) x=true ∧ Duet.Holds (result (turns n) x) (rotate n i) := by
  induction n generalizing x i with
  | zero => exact ⟨rfl,h⟩
  | succ n ih =>
    obtain ⟨a,b⟩ := Duet.correct h .turn
    obtain ⟨c,d⟩ := ih b
    obtain ⟨_,_,_,u,v⟩ := join (Duet.packet .turn) (turns n) (fun _ => false) x
    rw [turns,u,v,a,c]
    exact ⟨rfl,d⟩

theorem roll (i : Duet.State) (n : Nat) :
    (rotate n i).val=(i.val+n)%4 := by
  induction n generalizing i with
  | zero => exact (Nat.mod_eq_of_lt i.isLt).symm
  | succ n ih =>
    have a : ∀ j : Duet.State, (Duet.act .turn j).val=(j.val+1)%4 := by decide
    rw [rotate,ih,a,Nat.mod_add_mod]
    congr 1
    omega

end Rule30.Watched.Control.Motion.Vault
