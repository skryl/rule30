import Rule30.HiddenTileCarry

/-!
Unbounded lists of unbounded signed words. A physical comparison
tests each residual column and restarts on ties. The total finite
patch has a linear bound in the sum of the original word lengths.
-/
namespace Rule30.HiddenTile.Carry
open Restart (Bits Job width gap duration)
open Difference (detector)

abbrev Fields := List Bits

def stages : Nat → Bits → List Job
  | 0,_ => []
  | n+1,a::b::xs =>
    let q := cut a b xs
    q.job::stages n q.high
  | _+1,_ => []

def hit (rs : List Job) := ∃ a∈rs, a.mismatch
def sized (rs : List Job) := ∀ a∈rs, Fits a

theorem empty : ¬hit [] := by simp [hit]

theorem first (a : Job) (rs : List Job) :
    hit (a::rs) ↔ a.mismatch ∨ hit rs := by simp [hit]

theorem joined (s t : List Job) : hit (s++t) ↔ hit s ∨ hit t := by
  simp [hit,or_and_right,exists_or]

theorem combine {s t : List Job} (h : sized s) (g : sized t) : sized (s++t) := by
  intro j hj
  exact (List.mem_append.mp hj).elim (h j) (g j)

theorem layers (n : Nat) (w : Bits) (len : w.length≤n) (e : w.length%2=0) :
    2*(stages n w).length≤w.length ∧ sized (stages n w) ∧ (hit (stages n w) ↔ value w≠0) := by
  induction n generalizing w with
  | zero =>
    have a : w=[] := List.length_eq_zero_iff.mp (by omega)
    simp [a,stages,sized,hit,show value []=0 by rfl]
  | succ n ih =>
    match w with
    | [] => simp [stages,sized,hit,show value []=0 by rfl]
    | [_] => simp at e
    | a::b::xs =>
      simp only [List.length_cons] at len e
      have c := column a b xs (by omega)
      have i := ih (cut a b xs).high (by omega) c.1
      rw [stages]
      rw [first,i.2.2,List.length_cons,List.length_cons,List.length_cons]
      exact ⟨by omega,by simpa [sized] using And.intro c.2.2.1 i.2.1,c.2.2.2⟩

def evenJobs (w : Bits) := stages w.length w

/-- For odd lengths retain both opposite completions. Neither
completion requires a decision about the input symbols. -/
def jobs (w : Bits) :=
  if w.length%2=0 then evenJobs w
  else evenJobs (w++[false])++evenJobs (w++[true])

theorem compare (w : Bits) :
    (jobs w).length≤2*w.length ∧ sized (jobs w) ∧ (hit (jobs w) ↔ value w≠0) := by
  unfold jobs evenJobs
  split
  · rename_i e
    have i := layers _ w (Nat.le_refl _) e
    exact ⟨by omega,i.2⟩
  have i := layers _ (w++[false]) (Nat.le_refl _) (by simp;omega)
  have j := layers _ (w++[true]) (Nat.le_refl _) (by simp;omega)
  rw [List.length_append,joined,i.2.2,j.2.2,append,append]
  simp only [List.length_append,List.length_cons,List.length_nil] at i j ⊢
  refine ⟨by omega,combine i.2.1 j.2.1,?_⟩
  have := parity w
  rw [show value [false]= -1 by rfl,show value [true]=1 by rfl]
  omega

def chain (rs : Fields) := rs.flatMap jobs

theorem records (rs : Fields) :
    (chain rs).length≤2*rs.flatten.length ∧ sized (chain rs) ∧
    (hit (chain rs) ↔ ¬∀ w∈rs, value w=0) := by
  induction rs with
  | nil => simp [chain,hit,sized]
  | cons w rs ih =>
    have a := compare w
    rw [show chain (w::rs)=jobs w++chain rs by rfl,List.length_append,
      List.flatten_cons,List.length_append,joined,a.2.2,ih.2.2]
    refine ⟨by omega,combine a.2.1 ih.2.1,?_⟩
    simp only [List.forall_mem_cons]
    by_cases e : value w=0 <;> simp [e]

def code (fields : Bits → Fields) := Restart.code (fun w => chain (fields w))

theorem correct (fields : Bits → Fields) (w : Bits) :
    detector.eventually ((code fields).row w) ↔ ¬∀ v∈fields w, value v=0 :=
  (Restart.correct _ _).trans (records _).2.2

theorem cost (rs : List Job) (h : sized rs) :
    width rs≤6053 ∧ duration rs≤66944*rs.length := by
  induction rs with
  | nil => simp [width,duration]
  | cons a rs ih =>
    have f := h a (by simp)
    have q := ih (fun b hb => h b (by simp [hb]))
    rw [width,duration,List.length_cons]
    unfold Fits at f
    unfold gap
    exact ⟨f.1,by omega⟩

theorem space (fields : Bits → Fields) (w : Bits) :
    ((code fields).data w).length≤6064+535552*(fields w).flatten.length := by
  have h := records (fields w)
  have u := cost _ h.2.1
  simp only [code,Restart.code,Restart.install,List.length_ofFn,Restart.base]
  omega

end Rule30.HiddenTile.Carry
