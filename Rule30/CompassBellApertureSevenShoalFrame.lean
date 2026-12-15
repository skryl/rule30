import Rule30.CompassBellApertureSevenShoalEdit

/-!
Retain the data window at each actual boundary. Changing one eligible
interior cell changes exactly one data token. Restarting on either tape
recovers the corresponding Rule 30 verdict.
-/
namespace Rule30.Watched.Control.Seven.Edge.Shoal
open Tag (Bits)

def Interior (cs : List Nat) (x n : Nat) (i : Int) :=
  1<i ∧ i+1+↑(length cs+n)+2<↑(extent cs x+2*n)

def Retry (v : Bits) (s : Row) (i : Int) :=
  (reaches v ↔ alarm.eventually s) ∧
  ∀ s' : Row,s i=false → s' i=true → (∀ j,j≠i → s j=s' j) →
    ∃ w,change v w ∧ snapshot w=shift s' ∧ (reaches w ↔ alarm.eventually s')

variable {k x : Nat} {cs : List Nat}

theorem Legal.ready (u : Legal k cs x) :
    let v := input k cs x
    let s := launch cs x
    ∃ h r,Path v s h r ∧
      ∀ n i,Interior cs x n i → Retry (states v (h n)).tape (run s n) i := by
  obtain ⟨h,r,p,q⟩ := u.running
  refine ⟨h,r,p,?_⟩
  intro n i l
  have f := q.2.1 n
  obtain ⟨a,g⟩ := (fit cs x u.paired).runAll u.large n
  unfold Frame trace at f
  rw [states,initial,f]
  rw [installed,moved] at a ⊢
  change Retry (raw _ _ _ _ _) _ _
  refine ⟨(a.restart g).trans (seen _),?_⟩
  intro s' m y j
  obtain ⟨b,c⟩ := a.replace (s':=shift s') (i:=i+1) (by have := l.1;omega) l.2
    (by rw [shift,Int.add_sub_cancel,m]) (by rw [shift,Int.add_sub_cancel,y])
    (fun z h => j (z-1) (by omega)) (k+n)
  exact ⟨_,c,b.snapshot _,(b.restart g).trans (seen _)⟩

end Rule30.Watched.Control.Seven.Edge.Shoal
