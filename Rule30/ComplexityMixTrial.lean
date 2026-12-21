import Rule30.ComplexityMixLayer

/-!
For each graph on the list, choose a witness path for the proof.
A single b-lane matrix sequence keeps the path live for all but
a fraction t / 2^b of the list after t layers. Witnesses are used
to choose the sequence for the whole list, never as data pins.
-/
namespace Rule30.Complexity.Uniform.Mix
set_option maxHeartbeats 4000000
set_option maxRecDepth 7800
set_option Elab.async false
variable {α β γ : Type} {n b : Nat}

open Reach (Path)
variable {x z : Fin n} {t : Nat}

theorem keep (l : List (Graph n)) (v : Graph n → Nat → Fin n) (r : Fin b)
    (start : ∀g∈l,v g 0=x)
    (step : ∀g∈l,∀t,allowed g (v g t) (v g (t+1))=true) (t : Nat) :
    ∃m : Trial n b,2^b*(miss l (fun g=>lit (wave g m (pack x r) t) (v g t))).length ≤ t*l.length := by
  induction t with
  | zero =>
    refine ⟨fun _ _ _=>false,?_⟩
    rw [miss,List.filter_eq_nil_iff.mpr ?_]
    · simp
    intro g e
    have h : lit (wave g (fun _ _ _=>false) (pack x r) 0) (v g 0)=true := by
      rw [wave,lit,exists_iff,start g e]
      exact ⟨r,decide_eq_true rfl⟩
    simp [h]
  | succ t ih =>
    obtain ⟨m,h⟩ := ih
    let u := fun g => wave g m (pack x r) t
    let f := fun g => lit (u g) (v g t)
    let good := l.filter f
    obtain ⟨a,p⟩ := protect (fun g=>g) u (fun g=>v g t) (fun g=>v g (t+1)) good (by
      intro g e
      obtain ⟨q,w⟩ := List.mem_filter.mp e
      exact ⟨w,step g q t⟩)
    let d : Trial n b := fun i=>if i=t then a else m i
    let j := fun g => lit (spread g a (u g)) (v g (t+1))
    have w (g : Graph n) : lit (wave g d (pack x r) (t+1)) (v g (t+1))=j g := by
      rw [wave,earlier g d m _ t (by intro i k;exact if_neg (by omega)),
        show d t=a from if_pos rfl]
    refine ⟨d,?_⟩
    simp only [w]
    apply Nat.le_trans (Nat.mul_le_mul_left (2^b) (losses l f j))
    rw [Nat.mul_add,Nat.succ_mul]
    exact Nat.add_le_add h (Nat.le_trans p (List.length_filter_le _ _))

def test (s : Node n b) (z : Fin n) (t : Nat) (m : Trial n b) (g : Graph n) :=
  lit (wave g m s t) z

theorem survives (r : Fin b) (l : List (Graph n)) (ok : ∀g∈l,Path g x z) (h : n≤t) :
    ∃m : Trial n b,2^b*(miss l (test (pack x r) z t m)).length ≤ t*l.length := by
  classical
  have witness (g : Graph n) :
      ∃v : Nat → Fin n,g∈l → v 0=x ∧ v t=z ∧ ∀k,allowed g (v k) (v (k+1))=true := by
    by_cases e : g∈l
    · obtain ⟨s,u,k⟩ := Reach.bounded.mp (ok _ e)
      obtain ⟨v,q,j,w⟩ := padding u
      exact ⟨v,fun _=>⟨q,j t (Nat.le_trans k h),w⟩⟩
    exact ⟨fun _=>x,fun p=>(e p).elim⟩
  let v := fun g=>(witness g).choose
  obtain ⟨m,k⟩ := keep (x:=x) l v r (fun g e=>((witness g).choose_spec e).1)
    (fun g e=>((witness g).choose_spec e).2.2) t
  refine ⟨m,Nat.le_trans (Nat.mul_le_mul_left _ (fewer l _ _ ?_)) k⟩
  intro g e d
  rw [show v g t=z from ((witness g).choose_spec e).2.1] at d
  exact d

theorem many (r : Fin b) (l : List (Graph n)) (ok : ∀g∈l,Path g x z)
    (h : n≤t) (c : 2*t≤2^b) (k : Nat) :
    ∃f : Fin k → Trial n b, 2^k*(miss l (fun g=>any (fun i=>test (pack x r) z t (f i) g))).length
      ≤ l.length := by
  apply amplify (fun g=>Path g x z) (test (pack x r) z t) _ k l ok
  intro ls u
  obtain ⟨m,p⟩ := survives r ls u h
  refine ⟨m,Nat.le_of_mul_le_mul_left ?_ (show 0<t from Nat.lt_of_lt_of_le
    (Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt) h)⟩
  rw [←Nat.mul_assoc,Nat.mul_comm t 2]
  exact Nat.le_trans (Nat.mul_le_mul_right _ c) p

end Rule30.Complexity.Uniform.Mix
