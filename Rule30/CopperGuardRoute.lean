import Rule30.CopperGuardHeader

/-!
Report at the destination of the first marked dispatch. Only
the moving header and the ordered gap comparisons appear in the
protocol. In particular inner drains never report by themselves.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard.Forward
open Pulse (Word)
open Plan (Target)
open CTS (next)
open Queue.Echo (Trace Launch)
open Seal (state)
open Siren (active)

inductive Reports (size d : Nat) (L : Trace) : Nat → Nat → Nat → Nat → Prop where
  | hit {s r i b t u} : Dispatch size d L s r i b t u →
      payload size d L s i b=2486 → Reports size d L s r i t
  | more {s r i b t u T} : Dispatch size d L s r i b t u →
      payload size d L s i b≠2486 → Reports size d L t u ((i+1)%size) T →
      Reports size d L s r i T

variable {p : Target} {L : Trace} {s r t u i j T a U : Nat} {w : Word} {b c : Bool}

theorem Reports.unique {d n : Nat} (h : Reports n d L s r i T)
    (g : Reports n d L s r i U) : T=U := by
  induction h with
  | hit f a =>
    cases g with
    | hit h _ => exact (f.unique h).2.1
    | more h b _ => obtain ⟨rfl,_,_⟩ := f.unique h;contradiction
  | more f a _ ih =>
    cases g with
    | hit h _ => obtain ⟨rfl,_,_⟩ := f.unique h;contradiction
    | more h _ k =>
      obtain ⟨_,rfl,rfl⟩ := f.unique h
      exact ih k

theorem head (h : Launch (target p).prog L s j (encode w)) (g : Near s r j)
    (d : Dispatch p.prog.size (width p) L s r (Bell.phase p i).val b t u) :
    ∃ v, w=b::v ∧ Near t u (j+12) ∧
      Launch (target p).prog L t (j+12) (encode v++render (active p i b)) := by
  cases w with
  | nil =>
    obtain ⟨_,_,k,_⟩ := d
    have := (k.unique (empty h g)).1
    contradiction
  | cons c v =>
    obtain ⟨_,_,k,z,y⟩ := receipt h g i
    obtain ⟨rfl,rfl,rfl⟩ := k.unique d
    exact ⟨v,rfl,z,y⟩

theorem sound (h : Launch (target p).prog L s j (encode w)) (g : Near s r j)
    (q : Reports p.prog.size (width p) L s r a T) (x : a=(Bell.phase p i).val) :
    Halts next p.marked (state p i w) := by
  induction q generalizing w i j with
  | @hit s r a b t u d f =>
    subst a
    obtain ⟨v,rfl,_,_⟩ := head h g d
    exact ⟨0,(alarm h i v b).mp f⟩
  | @more s r a b t u T d f _ ih =>
    subst a
    obtain ⟨v,rfl,l,m⟩ := head h g d
    have e := mt (alarm h i v b).mpr f
    rw [Siren.safe e] at m
    change Launch _ _ _ _ (encode v++encode (Bell.emit p i b)) at m
    rw [←coupled] at m
    obtain ⟨n,z⟩ := ih m l (Bell.rotation p i)
    exact ⟨n+1,by rw [iterateSource,Seal.consume];exact z⟩

theorem route (h : Launch (target p).prog L s j (encode w)) (g : Near s r j)
    (a : Halts next p.marked (state p i w)) :
    ∃ T, Reports p.prog.size (width p) L s r (Bell.phase p i).val T := by
  obtain ⟨n,f⟩ := a
  induction n generalizing s r i j w with
  | zero =>
    cases w with
    | nil => have e : ([] : Word).head?=some true := f.2;contradiction
    | cons b w =>
      obtain ⟨t,_,d,_⟩ := receipt h g i
      exact ⟨t,.hit d ((alarm h i w b).mpr f)⟩
  | succ n ih =>
    cases w with
    | nil => rw [Seal.frozen] at f;exact False.elim (by have e := f.2;cases e)
    | cons b w =>
      obtain ⟨t,u,d,l,m⟩ := receipt h g i
      by_cases e : p.marked (state p i (b::w))
      · exact ⟨t,.hit d ((alarm h i w b).mpr e)⟩
      rw [iterateSource,Seal.consume] at f
      rw [Siren.safe e] at m
      change Launch _ _ _ _ (encode w++encode (Bell.emit p i b)) at m
      rw [←coupled] at m
      obtain ⟨U,z⟩ := ih m l f
      exact ⟨U,.more d (mt (alarm h i w b).mp e) (by rw [Bell.rotation];exact z)⟩

end Rule30.Rotor.Front.Pair.Compass.CopperGuard.Forward
