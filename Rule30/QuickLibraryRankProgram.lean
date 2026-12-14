import Rule30.QuickLibraryRankRange

/-!
Any pair can be supplied to the two consecutive writes. The encoder
changes only the two corresponding initial data sites. Changing them
preserves the upper launch and the entire initial lower payload.
-/
namespace Rule30.Quick.Seven.Library.Rank
open Braid Seal Courier

def atWrite (j r : Int) (n : Nat) (p : Plan) (m : Nat) :=
  m*periodAt n+(contact j r+p.writeAt)

def set (x : Row) (r : Int) (t : Nat) (b : Bool) :=
  if moving x t r=b then x else Seal.edit x r

def request (x : Row) (j r : Int) (n : Nat) (p : Plan) (c d : Bool) :=
  let y := set x (r-1) (atWrite j r n p 6) c
  set y (r-2) (atWrite j r n p 7) d

variable {x y : Row} {j r : Int} {n : Nat} {p : Plan} {s : Keys}

theorem Device.literal (g : Device x j r n p s) (e : Upper (r-1) y x) (m : Nat) :
    earlier y j r n p m=moving y (atWrite j r n p (2*m)) (r-1) ∧
    later y j r n p m=moving y (atWrite j r n p (2*m+1)) (r-2) := by
  unfold earlier later result atWrite
  rw [g.advance e,g.stop e]
  simp only [row,front,saved,data,Courier.visit,Seal.choose,atDate,Seal.read,←moving_add]
  simp [Nat.add_assoc]

theorem setting (x : Row) (r : Int) (t : Nat) (b : Bool) :
    let y := set x r t b
    moving y t r=b ∧ Upper r y x ∧ ∀ u<r, y u=x u := by
  dsimp only [set]
  split
  next h => exact ⟨h,fun _ _ => rfl,fun _ _ => rfl⟩
  next h =>
    have a : Upper r (Seal.edit x r) x := fun u _ => if_neg (by omega)
    have f : moving (Seal.edit x r) t r≠moving x t r := by
      intro z
      exact (Seal.edit_exact x r r).mpr rfl ((invariant a t).mp z)
    refine ⟨?_,a,fun u _ => if_neg (by omega)⟩
    cases e : moving x t r <;> cases z : moving (Seal.edit x r) t r <;>
      cases b <;> simp [e,z] at h f ⊢

theorem Device.program (g : Device x j r n p s) (e : Upper (r-1) y x) (c d : Bool) :
    let z := request y j r n p c d
    Upper (r-1) z x ∧ Upper (r-1) z y ∧ (∀ u<r-2, z u=y u) ∧
    ∀ k m, earlier z j r n p (round k m)=c ∧ later z j r n p (round k m)=d ∧
      Pair (meeting z j r n p s (round k m)) r false c d := by
  intro z
  let w := set y (r-1) (atWrite j r n p 6) c
  have h := setting y (r-1) (atWrite j r n p 6) c
  have f := setting w (r-2) (atWrite j r n p 7) d
  have a : Upper (r-1) z y := fun u hu =>
    (f.2.1 u (by omega)).trans (h.2.1 u hu)
  have v : Upper (r-1) z x := fun u hu => (a u hu).trans (e u hu)
  refine ⟨v,a,fun u hu => (f.2.2 _ hu).trans (h.2.2 _ (by omega)),fun k m => ?_⟩
  have fixed := (g.runs z (prior v)).stable k m
  have early : earlier z j r n p (round k m)=c := by
    rw [fixed.1,(g.literal v 3).1]
    exact (above f.2.1 _ _ (by omega)).trans h.1
  have late : later z j r n p (round k m)=d := by
    rw [fixed.2,(g.literal v 3).2]
    exact f.1
  exact ⟨early,late,by rw [←early,←late]; exact g.meet v _⟩

theorem Device.keep (g : Device x j r n p s) (e : Upper (r-3) y x) :
    request y j r n p (earlier x j r n p 3) (later x j r n p 3)=y := by
  have z : Upper (r-1) x x := fun _ _ => rfl
  rw [request,(g.literal z 3).1,(g.literal z 3).2]
  simp only [set,show 2*3=6 by rfl,show 6+1=7 by rfl,above e (atWrite j r n p 6) (r-1) (by omega),
    above e (atWrite j r n p 7) (r-2) (by omega),if_pos]

theorem Device.programmed (g : Device x j r n p s) (e : Upper (r-1) y x)
    (c d : Bool) (k m : Nat) :
    let z := request y j r n p c d
    let u := earlier x j r n p 3
    let v := later x j r n p 3
    let a := launch z n (round k m)
    (c≠u → First a j (r-1)) ∧
    (c=u → d≠v → First a j (r-2)) ∧
    (c=u → d=v → Upper (r-3) a x) := by
  obtain ⟨a,_,_,f⟩ := g.program e c d
  obtain ⟨b,w,_⟩ := f k m
  have u := g.control a (round k m)
  dsimp only at u
  rw [b,w] at u
  exact ⟨fun t => (u.1 t).2,fun t z => (u.2.1 t z).2,u.2.2⟩

end Rule30.Quick.Seven.Library.Rank
