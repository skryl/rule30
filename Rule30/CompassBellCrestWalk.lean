import Rule30.CompassBellCrestMatches

/-!
All address changes are made at a successful comparison. A hit
may be a clearance inside a write. The reader suppresses those
including the clearance exposing a temporarily empty suffix.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan
open Pulse (Word)
open Plan (Target)
open Ruler (frame)
open Port (master)
open Port.Signal (size grow steps nextWord)

def reader (B : Nat) (d : Word) (p : Target) (w : Word) : Reader :=
  ⟨B,d,p,w,board B d w⟩

variable {B : Nat} {d w : Word} {p : Target}

theorem rows (t : Nat) : (reader B d p w).row t=
    frame (master d) (cycle (base B w)+t) := by
  rw [Reader.row,reader,board,entry,Ruler.add]

theorem Ready.begin (s : Ready B d w) (p : Target) :
    (reader B d p w).Segment 0 (tick B p w 0) 0 w.length := by
  let r := reader B d p w
  let a := rank B 0 w
  let h := photo d a (frame (master d) (date B p 0 w))
  have f := s.ages p 0
  change cycle (base B w)+tick B p w 0=date B p 0 w at f
  have m := (ceiling B p 0 w s.input).2.1
  have t := nonzero (base B w)
  have g : Reader.Matches r (.equal a h) (cycle (base B w)) 0 (tick B p w 0) (due a) := by
    refine ⟨Nat.zero_le _,by unfold a;omega,?_⟩
    intro k
    rw [Test.check,decide_eq_true_eq,f]
    unfold r h
    rw [rows]
    exact photo_eq d a _ _
  have e := g.count (j:=0) (n:=w.length) 0 (by rfl)
  rwa [Nat.mul_zero,Nat.add_zero] at e

theorem travel (t j : Nat) (u : Word) (v : Nat)
    (h : cycle (base B w)+t=date B p j u)
    (g : cycle (base B w)+v=date B p (j+1) (nextWord p j u))
    (hit : (reader B d p w).scan t=some (j,j+u.length)) :
    (reader B d p w).Segment (t+1) v (j+1) (j+1+(nextWord p j u).length) := by
  have f := (reader B d p w).after hit
  change (reader B d p w).state (t+1)=prepare B p j (j+u.length)
    ((reader B d p w).row t 11) at f
  have y (i : Nat) : (reader B d p w).row i=
      frame (master (reader B d p w).data) (cycle (base B w)+i) := rows i
  cases u with
  | nil =>
    have p0 := Port.Signal.positive (B+j)
    have div : size (B+(j+1)) ∣ cycle (base B w)+v := by
      rw [g,nextWord,date];exact Nat.dvd_mul_right _ _
    rw [date,body] at h
    rw [nextWord,date,body,←Nat.add_assoc,grow] at g
    have e := Reader.alignment y (t:=t+1) (by omega)
      (by rw [←Nat.add_assoc B,grow];omega) div
    simp only [List.length_nil,Nat.add_zero,prepare,↓reduceIte] at f
    rw [nextWord,List.length_nil,Nat.add_zero]
    simpa only [Nat.mul_zero,Nat.add_zero] using e.count (j:=j+1) (n:=j+1) 0 f
  | cons b z =>
    rw [rows,h,head] at f
    let k := t+pop B p j b z
    have bnd := span B p j b z
    have p0 := Port.Signal.positive (B+j)
    have a : cycle (base B w)+k=date B p (j+1) z := by
      unfold k
      rw [←Nat.add_assoc,h,advance]
    have e := Reader.alignment y (t:=t+1) (u:=k) (b:=B+(j+1))
      (by unfold k;omega) (by unfold k;omega)
      (by rw [a,date];exact Nat.dvd_mul_right _ _)
    rw [nextWord] at g ⊢
    cases z with
    | nil =>
      rw [List.nil_append] at g ⊢
      have l := appendFresh B p (j+1) (emit p j b)
      rw [show v=k+size (B+(j+1))*body p (j+1) (emit p j b) by omega]
      apply e.count
      simpa only [List.length_singleton,prepare,Nat.add_one_ne_self,↓reduceIte] using f
    | cons c z =>
      let n := j+1+z.length+1
      have nn : n≠j ∧ n≠j+1 := by unfold n;omega
      rw [List.length_cons,List.length_cons,show j+(z.length+1+1)=n by unfold n;omega,
        prepare,if_neg nn.1,if_neg nn.2] at f
      have l := appendTurns B p (j+1) c z (emit p j b)
      rw [List.cons_append] at g
      rw [List.length_append,List.length_cons,
        show j+1+(z.length+1+(emit p j b).length)=n+(emit p j b).length by unfold n;omega]
      rw [show B+(j+1)+z.length=B+n-1 by unfold n;omega] at l
      rw [show v=k+due (B+n-1)*turns p n (emit p j b) by unfold n at *;omega]
      cases z0 : turns p n (emit p j b) with
      | zero =>
        rw [z0] at f
        rw [Nat.mul_zero,Nat.add_zero]
        simpa only [Nat.mul_zero,Nat.add_zero] using
          e.count (j:=j+1) (n:=n+(emit p j b).length) 0 f
      | succ q =>
        rw [z0] at f
        exact e.echo y _ _ f

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan
