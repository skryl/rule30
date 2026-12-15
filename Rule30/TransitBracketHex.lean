import Rule30.TransitBracketSharp
import Rule30.TransitDriftRing

/-!
On the three-entry Ring pilot, the minimal bracket is 832 ticks
wide. Apart from the isolated empty input, every installed age
belongs to one of two classes modulo 832.
-/
namespace Rule30.Transit.Bracket.Hex
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Ring (body)
open Drift.Hex (reports)
open _root_.Rule30.Plan (pilot)

def board : Bracket.Plan Word where
  seed := HeadPilot.seed
  edge := ⟨0,HeadPilot.leftmost⟩
  age := fun w => 32*(body w+1)+1
  row := Ring.code.row
  prepared := by
    intro w
    rw [Ring.encoded,Ring.row,HeadPilot.live,Ring.launch,Ring.scale,Nat.mul_zero,
      Nat.pow_zero,Nat.one_mul]
  positive := reports

theorem unique {x y : Word} (h : body x=body y) : x=y := by
  induction x generalizing y with
  | nil =>
    by_cases e : y=[]
    · exact e.symm
    have := Ring.large e
    rw [body] at h;omega
  | cons b x ih =>
    cases y with
    | nil =>
      have := Ring.large (show b::x≠[] by simp)
      change body (b::x)=12 at h
      omega
    | cons c y =>
      have := Ring.digits b x.head?
      have := Ring.digits c y.head?
      rw [body,body] at h
      have u := ih (y:=y) (by omega)
      subst y
      cases b <;> cases c <;> simp [Ring.digit] at h ⊢

theorem residues (x : Word) :
    body x=12 ∨ (198≤body x ∧ (body x%26=20 ∨ body x%26=22)) := by
  by_cases h : x=[]
  · exact .inl (by rw [h];rfl)
  refine .inr ⟨Ring.large h,?_⟩
  have u := Ring.reduced x
  have v := (Ring.shape x).2
  have e : Ring.headCode x.head?=7 ∨ Ring.headCode x.head?=9 := by
    cases x with
    | nil => contradiction
    | cons b x => cases b <;> rw [List.head?_cons] <;> decide
  omega

theorem bound {m L : Nat} (h : board.bracket m L) : 832≤L := by
  obtain ⟨x,y,z,a,b,c,l,r,g,_⟩ := h
  have left : body x≠body y := fun e => a ((unique e).symm ▸ b)
  have right : body y≠body z := fun e => c ((unique e) ▸ b)
  change 32*(body x+1)+1≤32*(body y+1)+1 at l
  change 32*(body y+1)+1≤32*(body z+1)+1 at r
  change 32*(body z+1)+1≤32*(body x+1)+1+L at g
  have := residues x
  have := residues y
  have := residues z
  omega

theorem fixed {m : Nat} (h : m ∣ 64) : board.bracket m 832 := by
  have a : board.age [false,false]=103841 := by decide
  have b : board.age [true,false]=103905 := by decide
  have c : board.age [false,true]=104673 := by decide
  have miss : ¬reports [false,false] := by
    rintro ⟨t,f⟩
    cases t with
    | zero => have := f.2;contradiction
    | succ t =>
      cases t with
      | zero => have := f.2;contradiction
      | succ t =>
        exact Queue.silent (p:=pilot)
          (c:=CTS.next (CTS.next (CTS.initial pilot.prog [false,false])))
          rfl t f
  refine ⟨[false,false],[true,false],[false,true],miss,⟨2,rfl,rfl⟩,Drift.Hex.pair,?_⟩
  rw [a,b,c]
  have u {i j : Nat} (v : i%64=j%64) : i%m=j%m := by
    rw [←Nat.mod_mod_of_dvd _ h,v,Nat.mod_mod_of_dvd _ h]
  exact ⟨by decide,by decide,by decide,u (by decide),u (by decide)⟩

theorem exactSpeed {p q m : Nat} (h : m ∣ 64) (pos : 0<q) (right : q≤p) :
    board.ray p q m ↔ p<832*q :=
  Plan.threshold pos right (fixed h) bound

end Rule30.Transit.Bracket.Hex
