import Rule30.QuickLibraryCourierCycle

/-!
The output at the upper receiver becomes a later address of the
recurring switch. On open visits to the lower receiver, its write
becomes that switch's selected record, up to a single fixed polarity.
The switch then retains the answer while writing the other record.
-/
namespace Rule30.Quick.Seven.Library.Courier
open Braid Seal

variable {x : Row} {r j : Int} {n t : Nat} {s : Keys} {i l b : Bool}

private theorem twice (g : Flip x (periodAt n) r) (u : Nat) (v : Int) (le : r≤v) :
    moving x (2*periodAt n+u) v=moving x u v := by
  by_cases eq : r=v
  · rw [←eq,Nat.two_mul,Nat.add_assoc,g.inverts,g.inverts,Bool.not_not]
  exact g.returns u 2 _ (by omega)

private theorem constant (g : Flip x (periodAt n) r) (u : Nat) :
    (moving x (2*periodAt n+u) (r-1) ^^ moving x u (r-1))=
      (moving x (2*periodAt n) (r-1) ^^ x (r-1)) := by
  induction u with
  | zero => rw [moving_zero,Nat.add_zero]
  | succ u ih =>
    rw [←Nat.add_assoc,moving_step,moving_step,
      twice g u (r-1+1) (by omega),twice g u (r-1+2) (by omega),←ih]
    have eq (a b c : Bool) : ((a ^^ c) ^^ (b ^^ c))=(a ^^ b) := by decide +revert
    exact eq _ _ _

private theorem together (g : Flip x (periodAt n) r) (u v : Nat) :
    (moving x (2*periodAt n+u) (r-1) ^^ moving x (2*periodAt n+v) (r-1))=
      (moving x u (r-1) ^^ moving x v (r-1)) := by
  have pair (a b c d : Bool) (e : (a ^^ b)=(c ^^ d)) : (a ^^ c)=(b ^^ d) := by decide +revert
  exact pair _ _ _ _ ((constant g _).trans (constant g _).symm)

private theorem polarity (a f : Nat → Bool) (alt : ∀ m, a (m+1)=(!a m))
    (per : ∀ m, f (m+2)=f m) : ∃ w : Bool, ∀ m, a m=false → f m=w := by
  refine ⟨if a 0 then f 1 else f 0,fun m => ?_⟩
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases show m=0 ∨ m=1 ∨ 2≤m by omega with h|h|h
    · rw [h]; intro e; rw [e]; rfl
    · rw [h,show 1=0+1 by rfl,alt]
      cases a 0 <;> simp
    rw [show m=m-2+2 by omega,per,show m-2+2=m-2+1+1 by omega,alt,alt,Bool.not_not]
    exact ih _ (by omega)

private theorem synchronize (g : Station x r n t s) (u : Nat) :
    ∃ f, (f=2 ∨ f=3) ∧ ∀ m, address x r n t s (m+f)=cell x r n u m := by
  have alt (m : Nat) := (g.run.reuse m).1
  have init : ∃ f, (f=2 ∨ f=3) ∧ address x r n t s f=cell x r n u 0 := by
    by_cases h : address x r n t s 2=cell x r n u 0
    · exact ⟨2,.inl rfl,h⟩
    refine ⟨3,.inr rfl,?_⟩
    rw [show 3=2+1 by rfl,alt]
    cases e : address x r n t s 2 <;> cases v : cell x r n u 0 <;> simp [e,v] at h ⊢
  obtain ⟨f,k,z⟩ := init
  refine ⟨f,k,fun m => ?_⟩
  induction m with
  | zero => rwa [Nat.zero_add]
  | succ m ih => rw [show m+1+f=m+f+1 by omega,alt,ih,recurring g.front]

theorem Receiver.later (g : Receiver x j r i l b n t s) (m f : Nat) (le : 2≤f) :
    m*periodAt n+(flight j r (command i l)+1)<Seal.loadTime n t s (m+f) := by
  have a := g.soon
  have h := Nat.mul_le_mul_right (periodAt n) le
  rw [Seal.loadTime,Seal.start,Nat.add_mul]
  omega

/-- Flip just the upper output after the write. On later visits this
    reverses the address. This is a separate comparison from changing
    the transmitted payload, which may also change the drive. -/
theorem reverse (x : Row) (r : Int) (u v : Nat) (le : u≤v) :
    moving (Seal.edit (moving x u) r) (v-u) r=(!moving x v r) := by
  have a : Rightmost (Seal.edit (moving x u) r) (moving x u) r :=
    ⟨(edit_exact _ _ _).mpr rfl,fun k hk => if_neg (by omega)⟩
  have h : moving (Seal.edit (moving x u) r) (v-u) r≠moving (moving x u) (v-u) r :=
    (a.after _).1
  rw [←moving_add,Nat.add_sub_of_le le] at h
  cases e : moving (Seal.edit (moving x u) r) (v-u) r <;> cases z : moving x v r <;>
    simp [e,z] at h ⊢

theorem Receiver.forward (g : Receiver x j r i l b n t s) :
    ∃ f, (f=2 ∨ f=3) ∧ ∀ m,
      let u := m*periodAt n+(flight j r (command i l)+1)
      let v := Seal.loadTime n t s (m+f)
      let a := moving x u r
      u<v ∧ address x r n t s (m+f)=a ∧
      choose a (Seal.load x r n t s (m+f+1))=result x r n t s (m+f) ∧
      moving (Seal.edit (moving x u) r) (v-u) r=(!a) := by
  obtain ⟨f,z,h⟩ := synchronize g.station (flight j r (command i l)+1)
  refine ⟨f,z,fun m => ?_⟩
  have lt := g.later m f (by omega)
  have p := (g.station.run.reuse (m+f)).2.1
  rw [h m] at p
  refine ⟨lt,h m,p,?_⟩
  have e := reverse x r _ _ (Nat.le_of_lt lt)
  change _=(!address x r n t s (m+f)) at e
  rw [h m] at e
  exact e

theorem Receiver.readback (g : Receiver x j r i l b n t s) :
    ∃ f w, (f=2 ∨ f=3) ∧ ∀ m, cell x r n (flight j r (command i l)) m=false →
      let u := m*periodAt n+(flight j r (command i l)+1)
      let v := Seal.loadTime n t s (m+f)
      let c := moving x u (r-1)
      u<v ∧ address x r n t s (m+f)=false ∧
      (Seal.load x r n t s (m+f)).2.1=(c ^^ w) ∧
      result x r n t s (m+f)=(!(c ^^ w)) ∧
      (Seal.load x r n t s (m+f+1)).2.1=(!(c ^^ w)) ∧
      moving (Seal.edit (moving x u) (r-1)) (v-u) (r-1)=(!(c ^^ w)) := by
  let k := flight j r (command i l)
  obtain ⟨f,z,h⟩ := synchronize g.station k
  let d := fun m => cell x (r-1) n (k+1) m ^^ (Seal.load x r n t s (m+f)).2.1
  have per (m : Nat) : d (m+2)=d m := by
    unfold d cell Seal.load atTick Seal.start Seal.read
    dsimp only
    rw [show (m+2)*periodAt n+(k+1)=2*periodAt n+(m*periodAt n+(k+1)) by
      rw [Nat.add_mul]; omega,
      show (m+2+f)*periodAt n+t+(Seal.times s).load=2*periodAt n+
        ((m+f)*periodAt n+t+(Seal.times s).load) by
          rw [show m+2+f=2+(m+f) by omega,Nat.add_mul]; omega]
    exact together g.station.front _ _
  obtain ⟨w,mark⟩ := polarity (cell x r n k) d (recurring g.station.front k) per
  refine ⟨f,w,z,fun m low => ?_⟩
  have hit := (h m).trans low
  have u := g.later m f (by omega)
  have split (a c v : Bool) (e : (a ^^ c)=v) : c=(a ^^ v) := by decide +revert
  have e : (Seal.load x r n t s (m+f)).2.1=(cell x (r-1) n (k+1) m ^^ w) :=
    split _ _ _ (mark m low)
  have ans := (g.station.run.write (m+f)).2.1
  have retained := (g.station.run.reuse (m+f)).2.1
  rw [hit] at ans retained
  change result x r n t s (m+f)=(!(Seal.load x r n t s (m+f)).2.1) at ans
  rw [e] at ans
  rw [ans] at retained
  refine ⟨u,hit,e,ans,retained,?_⟩
  have a := reverse x (r-1) _ _ (Nat.le_of_lt u)
  change _=(!(Seal.load x r n t s (m+f)).2.1) at a
  rw [e] at a
  exact a

end Rule30.Quick.Seven.Library.Courier
