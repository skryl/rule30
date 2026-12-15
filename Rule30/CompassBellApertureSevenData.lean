import Rule30.CompassBellApertureSevenRows

/-!
The second pass accumulates four-valued data in the high phase bits.
The low phase bit tells every data cell whether the clock has ended.
-/
namespace Rule30.Watched.Control.Seven.Scan
open Tag Token

def Progress (p : Phase) (x : Tape) (q : Phase) (y : Tape) :=
  ∃ n : Nat, 0<n ∧ chip.Clear (chip.state p x) n (chip.state q y)

variable {p q r : Phase} {a b c : Tape}

theorem Progress.trans (h : Progress p a q b) (g : Progress q b r c) : Progress p a r c := by
  obtain ⟨n,l,i⟩ := h
  obtain ⟨m,k,j⟩ := g
  exact ⟨n+m,by omega,i.add j⟩

theorem Progress.push (h : Progress p a q b) (g : chip.reach q b) : chip.reach p a := by
  obtain ⟨_,_,e⟩ := h
  exact e.push g

theorem progress (h : chip.Pass p a q b) (v : 0<a.length) : Progress p a q b := by
  obtain ⟨n,l,e⟩ := h.run
  exact ⟨n,by omega,e⟩

def response (last : Bool) (t : Time) (x y z : Digit) :=
  if last then finish t x y z else [di t x z]

theorem data (last : Bool) (t : Time) (x y : Line) (m : Nat) :
    chip.Pass (carry last 0) (cells m (fun i => dd t (x i) (y i)))
      (carry last (accum y m))
      (parts m (fun i => response last t (x i) (y i) (P y i))) := by
  apply scan m (fun i => carry last (accum y i)) (fun i => [dd t (x i) (y i)])
    (fun i => response last t (x i) (y i) (P y i))
  intro i _
  have a := item (carry last (accum y i)) (dd t (x i) (y i)) (by simp)
  rw [offset,advance,sum,emit,(recover _ _).1,sum] at a
  simp only [(recover _ _).2] at a
  exact a

theorem continueScan (n m : Nat) (t : Time) (u x y : Line) :
    chip.Pass 0 (second n m t u x y false) (carry false (accum y m))
      (third n m t u x (P y) (carry false (accum y m))) := by
  have a := (keep n u).append (item 0 (sd false) (by simp))
  have e := hold (carry false (accum y m)) (ed t) (by simp) rfl
  rw [emit,(recover _ _).2,if_neg (by decide)] at e
  exact (a.append (data false t x y m)).append e

def produce (t : Time) (x : Line) : Line :=
  fun i => cell t (lag x 2 i) (lag x 1 i) (x i)
def trip (t : Time) (x : Line) (i : Nat) :=
  gate t (lag x 2 i) (lag x 1 i) (x i)
def result (t : Time) (x : Line) (i : Nat) : Tape :=
  (if trip t x i then alert else []) ++ [di (t+1) (produce t x i) (produce t x i)]

theorem evaluated {m k : Nat} (bound : m≤2^k) (t : Time) (x : Line) :
    let y := power P x (period k-2)
    chip.Pass 1 (cells m (fun i => dd t (x i) (y i))) (carry true (accum y m))
      (parts m (result t x)) := by
  let y := power P x (period k-2)
  have a := data true t x y m
  have e : parts m (fun i => response true t (x i) (y i) (P y i))=parts m (result t x) := by
    apply congr
    intro i l
    obtain ⟨p,q⟩ := decode x (k:=k) (i:=i) (by omega)
    rw [show period k-1=period k-2+1 by have := positive k;omega,power] at p
    have e₁ : x i-P y i=lag x 1 i := by
      change x i-P (power P x (period k-2)) i=_
      rw [p,D]
      exact (show ∀ a b : Digit,a-(a-b)=b by decide) _ _
    have e₂ : x i-2*P y i+y i=lag x 2 i := by
      unfold y
      rw [p,q,difference,D]
      exact (show ∀ a b c : Digit,a-2*(a-b)+(a-b-b+c)=c by decide +kernel) _ _ _
    dsimp only [response,if_true,finish]
    rw [e₁,e₂]
    rfl
  rw [e] at a
  exact a

def issued (n m : Nat) (t : Time) (x : Line) (p : Phase) :=
  cells (2*n) (fun i => ki (clock i)) ++ [si] ++ parts m (result t x) ++
    [di (t+1) 0 0,di (t+1) 0 0,ei (t+1) p]

theorem issueScan {m k : Nat} (bound : m≤2^k) (t : Time) (u x : Line) :
    let y := power P x (period k-2)
    chip.Pass 4 (second (period k) m t u x y true) (carry true (accum y m))
      (issued (period k) m t x (carry true (accum y m))) := by
  have a := (grow (period k) u).append (item 4 (sd true) (by simp))
  have e := hold (carry true (accum (power P x (period k-2)) m)) (ed t) (by simp) rfl
  rw [emit,(recover _ _).2,if_pos rfl] at e
  exact (a.append (evaluated bound t x)).append e

theorem marked {t : Time} {x : Line} {i m : Nat}
    (l : i<m) (h : trip t x i=true) (n : Nat) (p : Phase) :
    chip.reach p (issued n m t x p) := by
  obtain ⟨u,v,a⟩ := expand (a:=result t x) l
  rw [result,h,if_pos rfl] at a
  rw [issued,a]
  simp only [List.append_assoc]
  repeat rw [←List.append_assoc]
  rw [List.append_assoc (_ ++ alert),List.append_assoc (_ ++ alert)]
  exact fired _ _ _

theorem notMarked {t : Time} {x : Line} {m : Nat}
    (h : ∀ i<m, trip t x i=false) (n : Nat) (p : Phase)
    (end0 : produce t x m=0) (end1 : produce t x (m+1)=0) :
    issued n m t x p=third (2*n) (m+2) (t+1) clock (produce t x) (produce t x) p := by
  have a : parts m (result t x)=cells m
      (fun i => di (t+1) (produce t x i) (produce t x i)) := by
    apply congr
    intro i l
    rw [result,h i l,if_neg (by decide),List.nil_append]
  rw [issued,third,a,longer,longer,end1,end0]
  simp [List.append_assoc]

end Rule30.Watched.Control.Seven.Scan
