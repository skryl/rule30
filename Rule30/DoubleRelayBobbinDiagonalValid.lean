import Rule30.DoubleRelayBobbinDiagonal

/-! The witness can always be chosen among correct, finite input
encodings with label zero and second counter zero. Behavior on
non-encodings is immaterial. -/
namespace Rule30.DoubleRelay.Bobbin.Diagonal
open Two
set_option Elab.async false

def Valid (n : Nat) : Prop :=
  ∃ (m : Nat) (p : Fin m → Instr (Fin m)) (s : Config (Fin m)),
    s.pc.val=0 ∧ s.x=2^(Universal.data p) ∧ s.y=0 ∧ n=Universal.number p s

theorem shape {n : Nat} (h : Valid n) :
    ∃ p,n=Universal.pack p (2^p) 0 0 0 0 := by
  obtain ⟨m,p,s,a,b,c,u⟩ := h
  exact ⟨Universal.data p,by rw [u,Universal.number,a,b,c]⟩

def Models (g : Nat → Prop) := ∀ (m : Nat) (p : Fin m → Instr (Fin m)) (s : Config (Fin m)),
  g (Universal.number p s) ↔ Run p s

theorem models : Models target := fun _ p s => Universal.fixed p s

variable {m : Nat} (d : Fin m → Instr (Fin m)) (e : Fin m)

theorem valid (f : Exit m) : Valid (request d e f) :=
  ⟨_,assembled d e f,trial d e f,first d e f,rfl,rfl,(self d e f).symm⟩

def CorrectAt (a : Answer m) (g : Nat → Prop) (n : Nat) :=
  ∃ k, let u := iterateSource (Two.step d) ⟨e,n,0⟩ k
       stopped d u ∧ (result a u=true ↔ g n)

def Obstruction (a : Answer m) (g : Nat → Prop) : Prop :=
  (∃ n,Valid n ∧ (Run d ⟨e,n,0⟩ ↔ g n)) ∧
  (∃ n,Valid n ∧ ¬CorrectAt d e a g n)

theorem obstruction (a : Answer m) {g : Nat → Prop} (t : ∀ n,Valid n → (g n ↔ target n)) :
    Obstruction d e a g := by
  constructor
  · let f : Exit m := fun _ => .halt
    let n := request d e f
    have r (i : Fin m) : body d e f (.ask i)=replace .ask .halt (d i) := rfl
    exact ⟨n,valid d e f,
      (((t n (valid d e f)).trans (diagonal d e f)).trans (embeddedCopy r ⟨e,n,0⟩)).symm⟩
  let f := invert a
  let n := request d e f
  refine ⟨n,valid d e f,?_⟩
  rintro ⟨k,h,z⟩
  have r (i : Fin m) : body d e f (.ask i)=replace .ask (f i) (d i) := rfl
  have u := ((t n (valid d e f)).trans (diagonal d e f)).trans
    ((embeddedUntil r ⟨e,n,0⟩ k h).trans (inverted d e a _ h))
  rw [z] at u
  have b : ¬g n := fun l => (u.mp l) l
  exact b (u.mpr b)

theorem modelObstruction (a : Answer m) {g : Nat → Prop} (t : Models g) :
    Obstruction d e a g := by
  apply obstruction
  rintro n ⟨l,p,s,_,_,_,rfl⟩
  exact (t l p s).trans (Universal.fixed p s).symm

end Rule30.DoubleRelay.Bobbin.Diagonal
