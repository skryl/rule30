import Rule30.CompassBellApertureSevenRows

/-!
The second pass accumulates four-valued data σ in the high phase bits.
The low phase bit tells every data σ cell whether the clock has ended.
-/
namespace Rule30.Watched.Control.Seven.Scan
open Tag Token

variable (σ : Scheme)

def ProgressBy (p : Phase) (x : Tape) (q : Phase) (y : Tape) :=
  ∃ n : Nat, 0<n ∧ (scanner σ).Clear ((scanner σ).state p x) n ((scanner σ).state q y)

variable {σ} {p q r : Phase} {a b c : Tape}

theorem ProgressBy.trans (h : ProgressBy σ p a q b) (g : ProgressBy σ q b r c) : ProgressBy σ p a r c := by
  obtain ⟨n,l,i⟩ := h
  obtain ⟨m,k,j⟩ := g
  exact ⟨n+m,by omega,i.add j⟩

theorem ProgressBy.push (h : ProgressBy σ p a q b) (g : (scanner σ).reach q b) : (scanner σ).reach p a := by
  obtain ⟨_,_,e⟩ := h
  exact e.push g

variable (σ)

theorem progress (h : (scanner σ).Pass p a q b) (v : 0<a.length) : ProgressBy σ p a q b := by
  obtain ⟨n,l,e⟩ := h.run
  exact ⟨n,by omega,e⟩

def response (last : Bool) (t : Time) (x y z : Digit) :=
  if last then finish σ t x y z else [di t x z]

theorem data (last : Bool) (t : Time) (x y : Line) (m : Nat) :
    (scanner σ).Pass (carry last 0) (cells m (fun i => dd t (x i) (y i)))
      (carry last (accum y m))
      (parts m (fun i => response σ last t (x i) (y i) (P y i))) := by
  apply scan σ m (fun i => carry last (accum y i)) (fun i => [dd t (x i) (y i)])
    (fun i => response σ last t (x i) (y i) (P y i))
  intro i _
  have a := item σ (carry last (accum y i)) (dd t (x i) (y i)) (by simp)
  rw [offset,advance,sum,emit,(recover _ _).1,sum] at a
  simp only [(recover _ _).2] at a
  exact a

theorem continueScan (n m : Nat) (t : Time) (u x y : Line) :
    (scanner σ).Pass 0 (second n m t u x y false) (carry false (accum y m))
      (third n m t u x (P y) (carry false (accum y m))) := by
  have a := (keep σ n u).append (item σ 0 (sd false) (by simp))
  have e := hold σ (carry false (accum y m)) (ed t) (by simp) rfl
  rw [emit,(recover _ _).2,if_neg (by decide)] at e
  exact (a.append (data σ false t x y m)).append e

def produce (t : Time) (x : Line) : Line :=
  fun i => cell t (lag x 2 i) (lag x 1 i) (x i)
def produceBy (t : Time) (x : Line) : Line :=
  fun i => cell t (lag x 2 i) (lag x 1 i) (x i) (σ.boundary t)
def probe (t : Time) (x : Line) (i : Nat) :=
  σ.test t (lag x 2 i) (lag x 1 i) (x i)
def result (t : Time) (x : Line) (i : Nat) : Tape :=
  (if probe σ t x i then alert else []) ++ [di (t+1) (produceBy σ t x i) (produceBy σ t x i)]

theorem evaluated {m k : Nat} (bound : m≤2^k) (t : Time) (x : Line) :
    let y := power P x (period k-2)
    (scanner σ).Pass 1 (cells m (fun i => dd t (x i) (y i))) (carry true (accum y m))
      (parts m (result σ t x)) := by
  let y := power P x (period k-2)
  have a := data σ true t x y m
  have e : parts m (fun i => response σ true t (x i) (y i) (P y i))=parts m (result σ t x) := by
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
  cells (2*n) (fun i => ki (clock i)) ++ [si] ++ parts m (result σ t x) ++
    (padding σ t ++ [ei (t+1) p])

theorem issueScan {m k : Nat} (bound : m≤2^k) (t : Time) (u x : Line) :
    let y := power P x (period k-2)
    (scanner σ).Pass 4 (second (period k) m t u x y true) (carry true (accum y m))
      (issued σ (period k) m t x (carry true (accum y m))) := by
  have a := (grow σ (period k) u).append (item σ 4 (sd true) (by simp))
  have e := hold σ (carry true (accum (power P x (period k-2)) m)) (ed t) (by simp) rfl
  rw [emit,(recover _ _).2,if_pos rfl] at e
  exact (a.append (evaluated σ bound t x)).append e

theorem marked {t : Time} {x : Line} {i m : Nat}
    (l : i<m) (h : probe σ t x i=true) (n : Nat) (p : Phase) :
    (scanner σ).reach p (issued σ n m t x p) := by
  obtain ⟨u,v,a⟩ := expand (a:=result σ t x) l
  rw [result,h,if_pos rfl] at a
  rw [issued,a]
  simp only [List.append_assoc]
  repeat rw [←List.append_assoc]
  rw [List.append_assoc (_ ++ alert),List.append_assoc (_ ++ alert),List.append_assoc (_ ++ alert)]
  exact fired σ _ _ _

theorem splitCells (m n : Nat) (a : Nat → Token) :
    cells (m+n) a=cells m a++cells n (fun i => a (m+i)) := by
  induction n with
  | zero => simp [cells,parts]
  | succ n ih =>
    rw [←Nat.add_assoc,longer,ih,longer,List.append_assoc]

theorem notMarked {t : Time} {x : Line} {m : Nat}
    (h : ∀ i<m, probe σ t x i=false) (n : Nat) (p : Phase)
    (tail : ∀ i<σ.extra,produceBy σ t x (m+i)=σ.fill t i) :
    issued σ n m t x p=third (2*n) (m+σ.extra) (t+1) clock (produceBy σ t x) (produceBy σ t x) p := by
  have a : parts m (result σ t x)=cells m
      (fun i => di (t+1) (produceBy σ t x i) (produceBy σ t x i)) := by
    apply congr
    intro i l
    rw [result,h i l,if_neg (by decide),List.nil_append]
  have b : cells σ.extra (fun i => di (t+1) (produceBy σ t x (m+i)) (produceBy σ t x (m+i))) =
      padding σ t := by
    apply congr
    intro i l
    simp only [tail i l]
  rw [issued,third,a,splitCells,b]
  simp [List.append_assoc]

abbrev Progress := ProgressBy plain

theorem Progress.trans (h : Progress p a q b) (g : Progress q b r c) : Progress p a r c :=
  ProgressBy.trans h g

theorem Progress.push (h : Progress p a q b) (g : chip.reach q b) : chip.reach p a :=
  ProgressBy.push h g

def trip (t : Time) (x : Line) (i : Nat) :=
  gate t (lag x 2 i) (lag x 1 i) (x i)

end Rule30.Watched.Control.Seven.Scan
