import Rule30.ForwardWaveRead

/-!
On the unmodified Queue encoding the first activation and its successive
westward handoffs read all input digits, one tentative zero and a terminal
marker. The marker forwards at the first pure power age above it.
-/
namespace Rule30.ForwardWave
open Rotor.Front.Pair.Compass
open Queue (launch)
open CTS (Program)
open Pulse (Word)
open ForwardBounce (AtLevel)
open ForwardBounce (stage depth point_depth one_date zero_date nil_date)

inductive Scan (p : Program) (w : Word) : Nat → Word → Nat → Prop
  | finish {s t} : Hop p w s none t → Scan p w s [] t
  | more {s t u b v} : Hop p w s (some b) t → Scan p w t v u → Scan p w s (b::v) u

variable {p : Program} {w v y : Word} {s n t u : Nat} {b : Bool}

theorem Scan.unique (a : Scan p w s v t) (c : Scan p w s y u) : v=y ∧ t=u := by
  induction a generalizing y with
  | finish a =>
    cases c with
    | finish c => exact ⟨rfl,(a.unique c).2⟩
    | more c _ => cases (a.unique c).1
  | more a _ ih =>
    cases c with
    | finish c => cases (a.unique c).1
    | more c d =>
      obtain ⟨e,rfl⟩ := a.unique c
      obtain ⟨rfl,rfl⟩ := ih d
      rw [Option.some.inj e]
      exact ⟨rfl,rfl⟩

theorem read (p : Program) (e : launch 0 w+s=stage n (b::v)) :
    Action p w (depth n (b::v)) s (some b) (s+2^(depth n (b::v))*turns (some b)) := by
  apply action (installed.mpr (by rw [e];exact point_depth false n (b::v)))
  cases b <;> simp [decode,depth] <;> split <;> omega

theorem pop (e : launch 0 w+s=stage n (b::v)) :
    launch 0 w+(s+2^(depth n (b::v))*turns (some b))=stage (n+1) v := by
  rw [←Nat.add_assoc,e]
  cases b
  · have z : stage n (false::v)+2^(3*n+1)=launch (3*(n+1)) v := zero_date false n v
    change stage n (false::v)+2^(3*n+1)*5=launch (3*(n+1)) v+2^(3*(n+1))
    rw [←z,Nat.pow_succ,Nat.mul_succ 3 n,Nat.pow_add _ _ 3,show 2^3=8 from rfl]
    omega
  have z : stage n (true::v)=launch (3*(n+1)) v := one_date false n v
  rw [z]
  simp [depth,stage,turns]

theorem extra (p : Program) (e : launch 0 w+s=stage n []) :
    Action p w (3*n+1) s (some false) (s+2^(3*n+1)*5) :=
  action (installed.mpr (by rw [e];exact ForwardBounce.nil_level false n))
    (by simp [decode])

theorem endAge (e : launch 0 w+s=stage n []) :
    launch 0 w+(s+2^(3*n+1)*5)=12*2^(3*n) := by
  have z : stage n []=2*2^(3*n) := nil_date false n
  rw [←Nat.add_assoc,e,z,Nat.pow_succ]
  omega

theorem endAction (p : Program) (e : launch 0 w+t=12*2^(3*n)) :
    Action p w (3*n+2) t none (t+2^(3*n+2)) := by
  have h : install p w (3*n+2) t := installed.mpr ⟨1,by
    rw [e,Nat.pow_add,show 2^2=4 from rfl];omega⟩
  simpa [turns] using (action (v:=none) h (by
    simp [decode]))

theorem endPower (e : launch 0 w+t=12*2^(3*n)) :
    launch 0 w+(t+2^(3*n+2))=2^(3*n+4) := by
  rw [←Nat.add_assoc,e,Nat.pow_add,Nat.pow_add,show 2^2=4 from rfl,
    show 2^4=16 from rfl]
  omega

theorem scan (p : Program) (e : launch 0 w+s=stage n v) :
    ∃ t, Scan p w s (v++[false]) t ∧ launch 0 w+t=2^(3*(n+v.length)+4) := by
  induction v generalizing s n with
  | nil =>
    have u := endAge e
    exact ⟨_,.more ⟨_,extra p e⟩ (.finish ⟨_,endAction p u⟩),endPower u⟩
  | cons b v ih =>
    obtain ⟨t,h,g⟩ := ih (pop e)
    rw [List.length_cons,show n+(v.length+1)=n+1+v.length by omega]
    exact ⟨t,.more ⟨_,read p e⟩ h,g⟩

theorem start (w : Word) : launch 0 w+1=stage 0 w := by simp [stage]

end Rule30.ForwardWave
