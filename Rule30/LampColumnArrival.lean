import Rule30.LampColumnTest

/-!
During transmission we only need two sites, 7 and 14 in the source
coordinates. This file locates two earlier wavefronts when the pulse
arrives. On the quiet branch one more known bit can be recovered by
using Rule 30 at site 25 on the penultimate row.
-/
namespace Rule30.Quick.LampColumn

open Seven (Seen strip0 base Loaded Flight)
open Seven.Jump (time front select source schedule)
open LampRelay (initial load valid socket choice address)

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

private theorem advanceStrip {x : Row} {j : Int} (h : Seen strip0 x j 0) (k : Nat) :
    Seen strip0 (run x (70*k)) (j-15*(k:Int)) 0 := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [Nat.mul_succ,run_add,show j-15*↑(k+1:Nat)=j-15*↑k-15 by omega]
    exact (Seven.complete ih).1.restart (by decide +kernel)

variable (n : Nat) (g : Fin 16) (a b : Bool) (u : Nat)

def pulseRow := source n (select g) a b

theorem early (t : Nat) (l : t+140<time n ∨ choice g a b=false ∧ t≤time n)
    (i : Int) (bnd : i≤25) : run (pulseRow n g a b) t i=base t i := by
  let f := select g
  have y : Loaded (pulseRow n g a b) 60 n (Seven.Jump.mask f a b) := fun _ _ => rfl
  obtain ⟨r,s,z⟩ := Seven.Jump.certified f a b
  have h := y.flight r (by unfold Seven.offset;omega)
  apply h.2.1 t _ i bnd
  unfold time at l
  change _ ∨ Seven.Jump.pulse f a b=false ∧ _ at l
  cases e : Seven.Jump.pulse f a b <;> rw [e] at z l <;> simp at z l <;> omega

theorem arriving (e : choice g a b=true) :
    Seen strip0 (run (pulseRow n g a b) (time n-140)) 15 0 ∧
    Seen strip0 (run (pulseRow n g a b) (time n-70)) 0 0 := by
  let f := select g
  have y : Loaded (pulseRow n g a b) 60 n (Seven.Jump.mask f a b) := fun _ _ => rfl
  obtain ⟨r,_,z⟩ := Seven.Jump.certified f a b
  change Seven.Jump.pulse f a b=true at e
  rw [if_pos e] at z
  let c := Seven.Jump.cert f a b
  have h := advanceStrip (y.enters r) (n+c.2.1)
  rw [show (15:Int)*↑(n+(Seven.Jump.cert f a b).2.1+2:Nat)-15-15*↑(n+c.2.1:Nat)=15 by
    unfold c;omega,←run_add,
    show (Seven.Jump.cert f a b).1+70*(n+c.2.1)=time n-140 by unfold c time;omega] at h
  refine ⟨h,?_⟩
  rw [show time n-70=(time n-140)+70 by unfold time;omega,run_add]
  exact (Seven.complete h).1.restart (by decide +kernel)

theorem before (t i : Nat) (l : t≤time n) (k : i<time n+25-t) :
    (Decade.word (LampRelay.load n g a b u) schedule t).testBit i=
      run (pulseRow n g a b) t (1+↑i) :=
  ((Seven.Jump.prepared n (select g) a b).frame
    (Seven.Jump.source_word _ _ _ _ _) t l i k).symm

theorem eastBit (t i : Nat) (l : t≤time n) :
    run (initial n g a b u) t (1+↑i)=
      (Decade.word (LampRelay.load n g a b u) schedule t).testBit i := by
  change run (Decade.start socket schedule (time n) (LampRelay.load n g a b u)) t _=_
  rw [(valid n g a b u).run socket t l,Decade.east]

private theorem oneMore (e : choice g a b=false) :
    run (pulseRow n g a b) (time n-1) 26=true := by
  have z := early n g a b (time n) (Or.inr ⟨e,by omega⟩) 25 (by decide)
  have p := early n g a b (time n-1) (Or.inr ⟨e,by omega⟩) 24 (by decide)
  have q := early n g a b (time n-1) (Or.inr ⟨e,by omega⟩) 25 (by decide)
  rw [base,show time n%7=0 by unfold time;omega] at z
  rw [base,show (time n-1)%7=6 by unfold time;omega] at p q
  change run _ _ 24=true at p
  change run _ _ 25=false at q
  change run _ _ 25=false at z
  rw [show time n=(time n-1)+1 by unfold time;omega,run,step] at z
  change localRule (run _ _ 24) (run _ _ 25) (run _ _ 26)=false at z
  rw [p,q] at z
  simpa [localRule] using z

def payload (p : Bool) := if p then front true else 0x221d443
def length (p : Bool) := if p then 25 else 26

theorem extended : Agree (address n (LampRelay.load n g a b u)) (payload (choice g a b))
    (length (choice g a b)) := by
  have h := LampRelay.data n g a b u
  cases e : choice g a b with
  | true => rw [e] at h;exact h
  | false =>
    rw [e] at h
    intro i hi
    change i<26 at hi
    by_cases k : i<25
    · rw [h i k]
      exact (show ∀ j : Fin 25, (front false).testBit j.val=
          (payload false).testBit j.val by decide +kernel) ⟨i,k⟩
    have p := before n g a b u (time n-1) 24 (by omega) (by unfold time;omega)
    have q := before n g a b u (time n-1) 25 (by omega) (by unfold time;omega)
    rw [early n g a b _ (Or.inr ⟨e,by omega⟩) _ (by decide),base,
      show (time n-1)%7=6 by unfold time;omega] at p
    rw [show (1:Int)+↑(25:Nat)=26 by decide,oneMore n g a b e] at q
    change Nat.testBit _ 24=false at p
    rw [show i=25 by omega,address,show time n=(time n-1)+1 by unfold time;omega,Decade.word]
    rw [Watched.tick_next _ _ 24,p,q]
    rfl

end Rule30.Quick.LampColumn
