import Rule30.CompassBellApertureSevenFlareRun
import Rule30.DrainUnique

/-!
One fixed marked CTS with real silent and firing inputs. The
appointed program never empties. Its standard Drain compilation
does empty exactly on the inputs detected by the physical row.
-/
namespace Rule30.Watched.Control.Seven.Edge.Flare
open Well (scanner Fires)
open Harbor (detector due out)
open Fuse (preload)

def input (m : Nat) (b : Bool) := b::List.replicate m false

theorem encoded (m : Nat) (b : Bool) : Fuse.code.row (input m b)=preload m b := by
  rw [Fuse.encoded,input,List.tail_cons,List.length_replicate]
  rfl

theorem phaseSignal (m : Nat) (b : Bool) (n : Nat) :
    out (preload m b) n=true ↔ b=true ∧ ∃ k,n=m+1+2*k := by
  cases b
  · rw [unmarked];simp
  by_cases h : n≤m
  · rw [firstBits _ _ h]
    exact iff_of_false (by decide) (by rintro ⟨_,k,e⟩;omega)
  obtain ⟨i,rfl⟩ : ∃ i,n=m+1+i := ⟨n-(m+1),by omega⟩
  rw [marked]
  simp

theorem station (m : Nat) (b : Bool) :
    let σ := machine
    let s := Fuse.code.row (input m b)
    let y := iterateSource CTS.next (source m b)
    ∃ j : Nat → Nat, (∀ n l,n<l → j n<j l) ∧
      (∀ n,j n+2^(15*(n+1))<j (n+1)) ∧
      (∃ t : Nat → Nat,∀ n,t n≤j n ∧ j n<t (n+1) ∧
        Quay.Linked σ (track m b) (15*n) (run s (15*n)) (y (t n))) ∧
      (∀ n,(source m b).tape.length≤j n ∧ Fires σ (out s n) (y (j n)) ∧
        (y (j n)).phase.val=(out s n).toNat) ∧
      (∀ i,(scanner σ).Mark (y i) ↔ ∃ n,j n=i ∧ detector.fires (run s (due n))) ∧
      (∀ u,detector.fires (run s u) ↔ ∃ n,u=due n ∧ (scanner σ).Mark (y (j n))) ∧
      (∀ i,(scanner σ).Mark (y i) ↔ b=true ∧ ∃ k,i=j (m+1+2*k)) := by
  rw [encoded]
  obtain ⟨j,h,g,t,f,w,q⟩ := (ordinary m b).ordinary (placed m b) machine
  refine ⟨j,h,g,t,fun n => ⟨(f n).1,(f n).2,
    (congrArg Fin.val (f n).2.1).trans (port _)⟩,w,q,?_⟩
  intro i
  constructor
  · intro a
    obtain ⟨n,rfl,_⟩ := (w i).mp a
    obtain ⟨d,k,rfl⟩ := (phaseSignal m b n).mp ((f n).2.mark.mp a)
    exact ⟨d,k,rfl⟩
  rintro ⟨d,k,rfl⟩
  exact (f _).2.mark.mpr ((phaseSignal m b _).mpr ⟨d,k,rfl⟩)

theorem detected (m : Nat) (b : Bool) :
    detector.eventually (Fuse.code.row (input m b)) ↔ b=true := by
  constructor
  · rintro ⟨j,p⟩
    exact ((Fuse.exactTimes m b j).mp p).1
  intro h
  exact ⟨_,(Fuse.exactTimes m b _).mpr ⟨h,0,rfl⟩⟩

theorem requests (m : Nat) (b : Bool) :
    Halts CTS.next (scanner machine).Mark (source m b) ↔
      detector.eventually (Fuse.code.row (input m b)) := by
  obtain ⟨j,_,_,_,_,f,g,_⟩ := station m b
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨n,_,e⟩ := (f i).mp h
    exact ⟨_,e⟩
  rintro ⟨t,h⟩
  obtain ⟨n,_,e⟩ := (g t).mp h
  exact ⟨_,e⟩

theorem live (m : Nat) (b : Bool) :
    ¬Halts CTS.next CTS.halted (source m b) := by
  obtain ⟨j,h,_,_,p,_⟩ := station m b
  let y := iterateSource CTS.next (source m b)
  have u (n : Nat) : n≤j n := by
    induction n with
    | zero => omega
    | succ n ih => have := h n (n+1) (by omega);omega
  have a (n : Nat) (x : Well.Config machine) :
      iterateSource CTS.next x (n+1)=CTS.next (iterateSource CTS.next x n) := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => exact ih (CTS.next x)
  rintro ⟨n,z⟩
  have d (k : Nat) : (y (n+k)).tape=[] := by
    induction k with
    | zero => exact z
    | succ k ih =>
      rw [←Nat.add_assoc]
      unfold y at ih ⊢
      rw [a,CTS.next,ih]
      exact ih
  have q := d (j n-n)
  rw [Nat.add_sub_of_le (u n)] at q
  have e : (y (j n)).tape.head?=some true := (p n).2.1.2.1
  rw [q] at e
  contradiction

abbrev goal := (scanner machine).target
def bits (m : Nat) (b : Bool) := Quay.tape machine (track m b) Fuse.east

theorem exhaustion (m : Nat) (b : Bool) :
    Halts CTS.next CTS.halted (Drain.initial goal (bits m b)) ↔
      detector.eventually (Fuse.code.row (input m b)) :=
  (Drain.exhaustion goal (bits m b)).symm.trans (requests m b)

theorem unique (m : Nat) (b : Bool) :
    (∃ n,Drain.Final goal (bits m b) n ∧
      ∀ i,Drain.Final goal (bits m b) i → i=n) ↔
      detector.eventually (Fuse.code.row (input m b)) := by
  constructor
  · rintro ⟨n,p,_⟩
    apply (exhaustion m b).mp
    refine ⟨n+1,?_⟩
    change (Drain.trace goal (bits m b) (n+1)).tape=[]
    rw [Drain.after _ _ _ p _ (by omega)];rfl
  intro h
  obtain ⟨n,_,p⟩ := Drain.terminal goal (bits m b) ((requests m b).mpr h)
  exact ⟨n,p,fun i g => Drain.unique _ _ _ _ g p⟩

end Rule30.Watched.Control.Seven.Edge.Flare
