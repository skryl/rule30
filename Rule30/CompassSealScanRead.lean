import Rule30.CompassSealScanShift

/-!
Composition of two forward positions on a binary index. The
first parses the address and tape. The second starts at the
low end and consumes one zero digit per history bit. All carries
and cyclic phases are finite for each fixed program.
-/
namespace Rule30.Rotor.Front.Pair.Compass.SealScan

open Pulse (Word)
open Plan (Target)
open Seal (serial initial payload)
variable (p : Target)

def decode (e : Nat) : Option (Word × Word) := do
  let (v,t) ← tape p e
  let u ← history p 0 e t
  return (u,v)

theorem part (e : Nat) (u v : Word) :
    decode p e=some (u,v) ↔ ∃ t, tape p e=some (v,t) ∧ history p 0 e t=some u := by
  unfold decode
  cases tape p e with
  | none => simp
  | some a =>
    obtain ⟨w,t⟩ := a
    cases g : history p 0 e t <;> simp [g]
    constructor
    · rintro ⟨rfl,rfl⟩;exact ⟨t,⟨rfl,rfl⟩,g⟩
    rintro ⟨_,⟨rfl,rfl⟩,f⟩
    exact ⟨Option.some.inj (g.symm.trans f),rfl⟩

theorem decoded (e : Nat) (u v : Word) :
    decode p e=some (u,v) ↔ e=serial p u v := by
  rw [part]
  constructor
  · rintro ⟨t,g,h⟩
    obtain ⟨j,d,k,rfl⟩ := aligned _ _ _ _ _ g
    rw [extracted _ _ _ _ k] at h
    obtain ⟨rfl,rfl⟩ := h
    change read p (Bell.phase p 0) (Bell.odd 0) _ _=some (v,Bell.terminal (payload p u)) at g
    rw [strip _ _ _ k,Nat.zero_add,parsed] at g
    rw [serial,Bell.launch,←g.2,show d-1+1=d by omega]
  intro a
  subst e
  refine ⟨tail p u,(launch ..).mpr ⟨u.length,rfl⟩,?_⟩
  have h := (Bell.shape p (payload p u) u.length v).2
  rw [serial,Bell.launch,extracted _ _ _ _ (by omega)]
  exact ⟨rfl,rfl⟩

theorem start (w : Word) :
    decode p (initial p w)=some ([],w) := (decoded ..).mpr rfl

def check (s e : Nat) :=
  match decode p s, decode p e with
  | some ([],w), some (u,v) => Sentinel.compare p (Bell.phase p 0) w u v
  | _,_ => false

theorem checked (w : Word) (e : Nat) :
    check p (initial p w) e=true ↔
      ∃ u v, e=serial p u v ∧ Sentinel.compare p (Bell.phase p 0) w u v=true := by
  rw [check,start]
  constructor
  · cases h : decode p e with
    | none => simp
    | some a =>
      obtain ⟨u,v⟩ := a
      exact fun f => ⟨u,v,(decoded ..).mp h,f⟩
  rintro ⟨u,v,g,f⟩
  rw [(decoded ..).mpr g]
  exact f

end Rule30.Rotor.Front.Pair.Compass.SealScan
