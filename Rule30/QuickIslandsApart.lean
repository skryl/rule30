import Rule30.QuickIslandsProgram
import Rule30.Locality

/-! Separation of instruction patches. Changing a finite part
of the instruction stream has no effect farther west, provided
a long enough series of blank slots follows that part. -/
namespace Rule30.Quick.Islands

/-- A signal at the fastest eastward speed cannot be hidden by
altering cells strictly west of its ray. -/
private theorem edge {x y : Row} {j : Int} {t : Nat}
    (h : ∀ k,j<k → k≤j+2*t → x k=y k)
    (g : run x t (j+t)=run y t (j+t)) : x j=y j := by
  induction t with
  | zero => simpa [run] using g
  | succ t ih =>
    apply ih (fun k a b => h k a (by omega))
    have b : run x t (j+↑(t+1:Nat))=run y t (j+↑(t+1:Nat)) :=
      light_cone (fun k a b => h k (by omega) (by omega))
    have c : run x t (j+↑(t+1:Nat)+1)=run y t (j+↑(t+1:Nat)+1) :=
      light_cone (fun k a b => h k (by omega) (by omega))
    rw [run,run,Rule30.step,Rule30.step,b,c,localRule,localRule,Bool.xor_left_inj,
      show j+↑(t+1:Nat)-1=j+t by omega] at g
    exact g

def stop (P : Plan) (n : Nat) : Plan := fun i => if i<n then P i else blank

theorem gap (P : Plan) (n m : Nat)
    (h : ∀ j,n≤j → j<m → P j=blank) (k : Nat)
    (l : width n≤k) (b : k<240*m) : rail P 0 k=base k := by
  have a (j : Nat) (_ : 0≤j) (u : j<0+m) : P j=stop P n j := by
    unfold stop
    split
    · rfl
    · exact h _ (by omega) (by omega)
  exact (joint P (stop P n) 0 m a k b).trans (far _ n
    (fun j r => if_neg (by omega)) _ l)

theorem apart (P Q : Plan) (n m : Nat)
    (space : width n+2*(240*n)≤240*m)
    (h : ∀ j,n≤j → j<m → P j=blank) (s : ∀ j≥n,P j=Q j)
    (k : Nat) (l : width n≤k) : rail P 0 k=rail Q 0 k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases b : k<240*m
    · have a (j : Nat) (p : n≤j) (q : j<m) : Q j=blank := (s j p).symm.trans (h j p q)
      exact (gap P n m h k l b).trans (gap Q n m a k l b).symm
    let x := row P (seed false)
    let y := row Q (seed false)
    have e : run x (240*n) (-↑k+↑(240*n:Nat))=run y (240*n) (-↑k+↑(240*n:Nat)) := by
      change run (row P _) _ _=run (row Q _) _ _
      rw [show -↑k+↑(240*n:Nat)= -↑(k-240*n:Nat) by omega,west,west,remaining P Q n s]
    have g (i : Int) (a : -↑k<i) (d : i≤ -↑k+2*↑(240*n:Nat)) : x i=y i := by
      obtain ⟨j,rfl⟩ : ∃ j : Nat,i= -↑j := ⟨(-i).toNat,by omega⟩
      change Decade.packed (rail P 0) _ _=Decade.packed (rail Q 0) _ _
      rw [Decade.west,Decade.west]
      exact ih j (by omega) (by omega)
    have z := edge g e
    unfold x y row at z
    rwa [Decade.west,Decade.west] at z

end Rule30.Quick.Islands
