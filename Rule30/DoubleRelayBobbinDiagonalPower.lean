import Rule30.DoubleRelayBobbinDiagonalRaise
import Rule30.DoubleRelayBobbinDiagonalValid

/-! The diagonal remains valid when the candidate receives 2^n in X.
Only the special self-input numbers need exponentiation. General
exponentiation from arbitrary raw inputs is never assumed. -/
namespace Rule30.DoubleRelay.Bobbin.Diagonal
open Two
set_option Elab.async false

variable {Q : Type}

theorem selfTest [DecidableEq Q] (qs : List Q) (cover : ∀q,q∈qs)
    (d : Q → Instr Q) (e : Q) {g : Nat → Prop} (h : Models g) :
    ∃ n,Valid n ∧ (Run d ⟨e,n,0⟩ ↔ g n) := by
  let f := Assemble.table d qs
  let i := Assemble.wire qs e
  obtain ⟨n,v,a⟩ := (modelObstruction f i (fun _ _ => false) h).1
  have u : Assemble.Closed d qs := fun _ _ => cover _
  exact ⟨n,v,(u.equivalent (c:=⟨e,n,0⟩) (cover e)).trans a⟩

abbrev Link (Q : Type) := Sum (Fin Raise.width) Q

def links (qs : List Q) : List (Link Q) :=
  List.ofFn Sum.inl ++ qs.map Sum.inr

theorem covers {qs : List Q} (l : ∀q,q∈qs) (i : Link Q) : i ∈ links qs := by
  cases i with
  | inl i => exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  | inr i => exact List.mem_append_right _ (List.mem_map.mpr ⟨i,l _,rfl⟩)

def raise (d : Q → Instr Q) (e : Q) : Link Q → Instr (Link Q)
  | .inl i => replace .inl (.decY (.inr e) (.inr e)) (Raise.table i)
  | .inr q => replace .inr .halt (d q)

theorem powered (d : Q → Instr Q) (e : Q) (n : Nat) (v : Valid n) :
    Run (raise d e) ⟨.inl Raise.entry,n,0⟩ ↔ Run d ⟨e,2^n,0⟩ := by
  obtain ⟨p,rfl⟩ := shape v
  let n := Universal.pack p (2^p) 0 0 0 0
  have a (i : Fin Raise.width) : raise d e (.inl i)=
      replace .inl (.decY (.inr e) (.inr e)) (Raise.table i) := rfl
  have b (i : Q) : raise d e (.inr i)=replace .inr .halt (d i) := rfl
  obtain ⟨k,h,u,z⟩ := Raise.prepared p (2^p)
  refine (embeddedUntil (endAt:=fun _ => .decY (.inr e) (.inr e)) a
    ⟨Raise.entry,n,0⟩ k h).trans ?_
  rw [forward]
  have go (s : Config (Fin Raise.width)) (hs : stopped Raise.table s)
      (hx : s.x=2^n) (hy : s.y=0) :
      Two.step (raise d e) (embed .inl s) = embed .inr ⟨e,2^n,0⟩ := by
    unfold stopped at hs
    simp [Two.step,embed,raise,hs,replace,hx,hy]
  rw [go _ h u z]
  exact embeddedCopy b _

theorem powerTest [DecidableEq Q] (qs : List Q) (cover : ∀q,q∈qs)
    (d : Q → Instr Q) (e : Q) {g : Nat → Prop} (h : Models g) :
    ∃ n,Valid n ∧ (Run d ⟨e,2^n,0⟩ ↔ g n) := by
  obtain ⟨n,v,u⟩ := selfTest (links qs) (covers cover) (raise d e) (.inl Raise.entry) h
  exact ⟨n,v,(powered d e _ v).symm.trans u⟩

variable {m : Nat} (d : Fin m → Instr (Fin m)) (e : Fin m)

def CorrectPower (a : Answer m) (g : Nat → Prop) (n : Nat) :=
  ∃ k, let u := iterateSource (Two.step d) ⟨e,2^n,0⟩ k
       stopped d u ∧ (result a u=true ↔ g n)

def PowerObstruction (a : Answer m) (g : Nat → Prop) : Prop :=
  (∃ n,Valid n ∧ (Run d ⟨e,2^n,0⟩ ↔ g n)) ∧
  (∃ n,Valid n ∧ ¬CorrectPower d e a g n)

theorem powerObstruction (a : Answer m) {g : Nat → Prop} (h : Models g) :
    PowerObstruction d e a g := by
  constructor
  · exact powerTest (List.ofFn id) (fun i => List.mem_ofFn.mpr ⟨i,rfl⟩) d e h
  let f := invert a
  obtain ⟨n,v,q⟩ := powerTest (layout m) all (body d e f) (.ask e) h
  refine ⟨n,v,?_⟩
  rintro ⟨k,b,z⟩
  have r (i : Fin m) : body d e f (.ask i)=replace .ask (f i) (d i) := rfl
  have u := q.symm.trans
    ((embeddedUntil r ⟨e,2^n,0⟩ k b).trans (inverted d e a _ b))
  rw [z] at u
  have j : ¬g n := fun l => (u.mp l) l
  exact j (u.mpr j)

theorem universal (a : Answer m) : PowerObstruction d e a target :=
  powerObstruction d e a models

end Rule30.DoubleRelay.Bobbin.Diagonal
