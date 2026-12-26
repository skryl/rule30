import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineLoad

/-! Store triples [zero, source, target]. The first cell clears
the eastern guard even for consecutive coordinates. The source
then controls an actual transfer at the target, at every odd
multiple of the target rank's period. The operations repeat
on the unmodified orbit. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Spine
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
open Switch.Register (right Shared Cycle)
attribute [local irreducible] cell Switch.Register.right


variable {x : Row} {p r : Frame} {j t s k n : Nat} {o i m : Int}
  {bs : List Bool} {b d : Bool}

theorem deliverBound (v : Mark x t i) (h : blankGap x o i) :
    wait o i≤t := by
  by_cases e : wait o i≤t
  · exact e
  have q : air x 0 o i := by
    intro u a z
    rw [Switch.Register.start,h _ a z]
  have g := early q (n:=t) (Int.le_refl _) (by unfold wait at e;omega)
  rw [Nat.zero_add,Switch.Register.start,v.diff] at g
  exact False.elim ((show ∀a : Bool,(!a)=a → False by decide) _ g)

theorem Image.guard (h : Image p r j s k bs) (l : n+1<bs.length)
    (g : bs[n]'(by omega)=false) :
    r.row (r.pos j s (k+n+1)+1)=false := by
  have z := h.valid.order (show k+n<k+n+1 by omega)
  by_cases u : r.pos j s (k+n+1)+1=r.pos j s (k+n)
  · rw [u,h.input _ (by omega),g]
  exact h.gaps n (by omega) _ (by omega) (by omega)

theorem Image.write (h : Image p r j s k bs) (l : n+2<bs.length)
    (g : bs[n]'(by omega)=false) (e : bs[n+1]'(by omega)=b) (f : bs[n+2]'l=d)
    (u : Nat) :
    let l := k+n+2
    let o := r.pos j s (k+n+1)
    let i := r.pos j s l
    wait o i≤pulse s l ∧ Write r.row j (due s l u) o i b d := by
  have z := h.valid
  have w := h.gaps (n+1) (by omega)
  rw [←Nat.add_assoc] at w
  have d₁ := h.input (n+1) (by omega)
  have d₂ := h.input (n+2) l
  rw [←Nat.add_assoc,e] at d₁
  rw [←Nat.add_assoc,f] at d₂
  have y := z.field.mark (k+n+2)
  have c := z.order (show k+n+1<k+n+2 by omega)
  have a := z.deep (k+n+2)
  exact ⟨deliverBound y w,deliver z.high z.left (y.odd u) (by omega)
    c w (.inl (h.guard (by omega) g)) d₁ d₂⟩

def code : List (Bool × Bool) → List Bool
  | [] => []
  | (b,d)::ds => false::b::d::code ds

@[simp] theorem codeSize (xs : List (Bool × Bool)) : (code xs).length=3*xs.length := by
  induction xs with
  | nil => rfl
  | cons u us ih =>
    rcases u with ⟨b,d⟩
    simp [code,ih]
    omega

theorem codePins (xs ys : List (Bool × Bool)) (b d : Bool) :
    let w := code (xs++(b,d)::ys)
    let n := 3*xs.length
    ∃l : n+2<w.length,w[n]'(by omega)=false ∧ w[n+1]'(by omega)=b ∧ w[n+2]'l=d := by
  have q : code (xs++(b,d)::ys)=code xs ++ false::b::d::code ys := by
    induction xs with
    | nil => rfl
    | cons u us ih =>
      rcases u with ⟨a,c⟩
      simp [code,ih]
  dsimp only
  simp only [q,←codeSize xs]
  refine ⟨by simp,?_,?_,?_⟩ <;>
    rw [List.getElem_append_right (by omega)] <;> simp [Nat.add_sub_cancel_left]

theorem instruction (v : Valid p j s) (f : Fresh p j s k)
    (xs ys : List (Bool × Bool)) (b d : Bool) (u : Nat) :
    let r := load p j s k (code (xs++(b,d)::ys))
    let l := k+3*xs.length+2
    let o := r.pos j s (k+3*xs.length+1)
    let i := r.pos j s l
    wait o i≤pulse s l ∧ Write r.row j (due s l u) o i b d := by
  obtain ⟨l,a,c,e⟩ := codePins xs ys b d
  exact (compile v f _).write l a c e u

theorem ordered (v : Valid p j s) (f : Fresh p j s k)
    (xs ys : List (Bool × Bool)) (b d : Bool) (u : Nat) :
    let r := load p j s k (code (xs++(b,d)::ys))
    let l := k+3*xs.length+2
    let o := r.pos j s (k+3*xs.length+1)
    let i := r.pos j s l
    due s l u + wait o i < due s (l+3) u := by
  have z := (instruction v f xs ys b d u).1
  have a := (atTime v.clock (k+3*xs.length+2)).1
  have w := Nat.le_mul_of_pos_right (pulse s (k+3*xs.length+2))
    (show 0<2*u+1 by omega)
  dsimp only [due]
  rw [show k+3*xs.length+2+3=k+3*xs.length+2+1+1+1 by omega,twice s (k+3*xs.length+2+1+1),twice s (k+3*xs.length+2+1),twice s (k+3*xs.length+2),
    Nat.add_mul,Nat.add_mul,Nat.add_mul]
  omega

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Spine
