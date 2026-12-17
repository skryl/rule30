import Rule30.TrackQuorumDenseGuard

/-! A hit must include a sufficiently deep observation outside any
fixed choice of one sample per branch ray. The rule can combine its
observations arbitrarily. The early part has no restrictions at all. -/
namespace Rule30.TrackQuorum.Dense
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

variable {p : CTS.Program} {w : Word} {k n t : Nat}

theorem given (p : CTS.Program) (w : Word)
    (time : Nat → Nat) (want : Nat → Bool) (k : Nat) :
    ∃u : Word,u.length=k ∧
      ∀i,w.length≤i → i<w.length+k → bit p (w++u) i (time i)=want i := by
  induction k with
  | zero => exact ⟨[],rfl,fun i a l => False.elim (by omega)⟩
  | succ k ih =>
    obtain ⟨u,a,r⟩ := ih
    let b := bit p (w++u) (w.length+k) (time (w.length+k)) ^^ want (w.length+k)
    refine ⟨u++[b],by simp [a],fun i l v => ?_⟩
    have c : (w++u).length=w.length+k := by rw [List.length_append,a]
    rw [←List.append_assoc]
    by_cases e : i=w.length+k
    · subst i
      have f := switch p (w++u) b [] (time (w.length+k))
      rw [c] at f
      rw [f]
      unfold b;simp [←Bool.xor_assoc]
    rw [prior p (w++u) _ (by omega),r i l (by omega)]

theorem imitate (h : Style p) (w : Word) (calendar : Nat → Nat) (N : Nat) :
    ∃v : Word,¬Halts CTS.next CTS.halted (CTS.initial p v) ∧
      (∀t : Nat,∀i : Int,↑t-i<↑(stamp p w.length) →
        run (row p v) t i=run (row p w) t i) ∧
      (∀j,j≤N → bit p v j (calendar j)=bit p w j (calendar j)) := by
  let z := w++[false]
  have l : z.length=w.length+1 := List.length_append
  obtain ⟨u,d,f⟩ := given p z calendar (fun j => bit p w j (calendar j)) (N+1)
  let endPart := tail (z++u)
  have a (t : Nat) (i : Int) (e : ↑t-i<↑(stamp p w.length)) :
      run (row p (z++u++endPart)) t i=run (row p w) t i := by
    have b : Queue.body (false::(u++endPart))=2^2*(1+2*Queue.body (u++endPart)) := by
      rw [Queue.body,Bool.toNat_false];omega
    have c := signed p (3*w.length+2)
    unfold stamp at e
    rw [List.append_assoc,show z=w++[false] from rfl,List.append_assoc]
    exact append p w b t i (by omega)
  refine ⟨z++u++endPart,dense h _,a,fun j b => ?_⟩
  by_cases m : z.length≤j
  · rw [prior p (z++u) _ (by rw [List.length_append];omega)]
    exact f j m (by omega)
  have c := order p (show 3*j+1<3*w.length+2 by omega)
  have y := signed p (3*j+1)
  exact a _ _ (by unfold stamp;omega)

def Chosen (p : CTS.Program) (calendar : Nat → Nat) (t : Nat) (i : Int) :=
  ∃j,t=calendar j ∧ i=tap p (3*j+1)+↑t

theorem witness {I : Type} (h : Style p) (site : I → Int) (time : I → Nat)
    (F : (I → Bool) → Prop) (calendar : Nat → Nat) (N : Nat)
    (limit : ∀j,↑(time j)-site j≤(N:Int))
    (hit : F (fun j => run (row p w) (time j) (site j)))
    (safe : ∀v,F (fun j => run (row p v) (time j) (site j)) →
      Halts CTS.next CTS.halted (CTS.initial p v)) :
    ∃j,↑(stamp p w.length)≤↑(time j)-site j ∧ ¬Chosen p calendar (time j) (site j) := by
  classical
  obtain ⟨v,b,a,c⟩ := imitate h w calendar N
  apply Classical.byContradiction
  intro e
  apply b
  apply safe
  have same (j : I) : run (row p v) (time j) (site j)=run (row p w) (time j) (site j) := by
    by_cases d : ↑(stamp p w.length)≤↑(time j)-site j
    · have u : Chosen p calendar (time j) (site j) :=
        Classical.byContradiction (fun r => e ⟨j,d,r⟩)
      obtain ⟨k,g,o⟩ := u
      have l : k≤N := by
        have r := limit j
        have s := TrackQuorum.bound p (3*k+1)
        unfold tap at o
        omega
      rw [o,g]
      exact c k l
    exact a _ _ (Int.lt_of_not_ge d)
  rw [funext same];exact hit

theorem fixedSite {I : Type} (h : Style p) (time : I → Nat)
    (F : (I → Bool) → Prop) (N : Nat) (limit : ∀j,time j≤N)
    (hit : F (fun j => transcript p w (time j)))
    (safe : ∀v,F (fun j => transcript p v (time j)) →
      Halts CTS.next CTS.halted (CTS.initial p v)) :
    ∃j,stamp p w.length≤time j ∧ ∀k,time j≠date p (3*k+1) := by
  obtain ⟨j,l,a⟩ := witness (w:=w) h (fun _ => 0) time F (fun k => date p (3*k+1)) N
    (fun i => by simp [limit i]) hit safe
  refine ⟨j,by omega,fun k x => a ⟨k,x,?_⟩⟩
  rw [x,signed]

end Rule30.TrackQuorum.Dense
