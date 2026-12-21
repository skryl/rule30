import Rule30.BobbinLogicTailPrimeEpochMemoryGrow

/-!
Release can be located by testing two fixed words at every tick,
without any prior knowledge of the count or the pulse phase.
The support moves with the exit ray. The statement concerns the
first match and makes no assertion about later repetitions.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

variable {x s : Tape} {n i j t : Nat} {a u : Trace} {b c : Bool}

def Event (x : Tape) (n t : Nat) (b : Bool) := Future (steps x t) n (tail b)

def First (x : Tape) (n t : Nat) (b : Bool) :=
  Event x n t b ∧ ∀j<t,∀c,¬Event x n j c

private def Clean (a : Trace) :=
  ∀j : Fin a.length, ∀c : Bool,
    agrees ((a++clock).drop j.val) (tail c)=false ∧
    ∀b : Bool, agrees ((a++tail b).drop j.val) (tail c)=false

private theorem leadOk : Clean lead := by unfold Clean;decide +kernel
private theorem clockOk : Clean clock := by unfold Clean;decide +kernel

private theorem late (h : Future x n u) (e : j≤u.length) :
    Future (steps x j) n (u.drop j) := by
  have p : Future x n (u.take j++u.drop j) := by rwa [List.take_append_drop]
  have r := (divide p).2
  rwa [List.length_take,Nat.min_eq_left e] at r

private theorem early (e : Clean a) (h : Future x n (a++line clock i (tail b)))
    (l : j<a.length) (c : Bool) : ¬Event x n j c := by
  intro f
  have p := e ⟨j,l⟩ c
  cases i with
  | zero =>
    change Future x n (a++tail b) at h
    have r := compatible (late h (by rw [List.length_append];omega : j≤_)) f
    exact Bool.noConfusion (r.symm.trans (p.2 b))
  | succ i =>
    rw [Epoch.succ,←List.append_assoc] at h
    have r := compatible (late (divide h).1 (by rw [List.length_append];omega : j≤_)) f
    exact Bool.noConfusion (r.symm.trans p.1)

private theorem after (e : Clean a) (h : Future x n (a++line clock i (tail b)))
    (l : j<a.length+24*i) (c : Bool) : ¬Event x n j c := by
  induction i generalizing a x j with
  | zero =>
    exact early e h (by omega) _
  | succ i ih =>
    by_cases p : j<a.length
    · exact early e h p _
    rw [Epoch.succ] at h
    obtain ⟨r,f⟩ := Nat.exists_eq_add_of_le (by omega : a.length≤j)
    rw [Event,f,steps_add]
    exact ih clockOk (divide h).2 (by change r<24+24*i; omega)

theorem incoming (hn : 2≤n) (q : Running x n (2*i+b.toNat) false)
    (d : drop x n=load s) :
    Future x (n+14) (lead++line clock i (tail b)) := by
  have p : Crystal.Piece (Crystal.film (stack 2) i
      ((stack b.toNat).reverse++register false)) (line start i (lead++tail b)) 14 6248 :=
    Crystal.Piece.lift (active b) regular rfl i
  rw [rotate (b:=start) (h:=lead) (c:=clock) rfl] at p
  exact p hn (input q.pulses q.mark) (Stage.unpack d).1

theorem first (hn : 2≤n) (q : Running x n (2*i+b.toNat) false)
    (d : drop x n=load s) : First x (n+14) (7+24*i) b := by
  have h := incoming hn q d
  refine ⟨?_,fun _ l c => after leadOk h l c⟩
  rw [Event,steps_add]
  exact release (divide h).2

theorem when (hn : 2≤n) (q : Running x n (2*i+b.toNat) false)
    (d : drop x n=load s) : First x (n+14) t c ↔ t=7+24*i ∧ c=b := by
  have h := first hn q d
  constructor
  · intro l
    have a : ¬t<7+24*i := fun u => h.2 _ u _ l.1
    have g : ¬7+24*i<t := fun u => l.2 _ u _ h.1
    have v : t=7+24*i := by omega
    rw [v] at l
    exact ⟨v,(codes c).2 _ (compatible l.1 h.1)⟩
  rintro ⟨rfl,rfl⟩
  exact h

end Field.Pair.Prime.Epoch.Half
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
