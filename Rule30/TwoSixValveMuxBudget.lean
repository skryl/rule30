import Rule30.TwoSixValveMuxBuffers

/-!
Count current Rule 30 samples, including the scanner. At most
six belong to the scanner and at most seventeen to the controller.
The two shared ports of each comparison line are addressed
in substep order. The addresses are external.
-/
namespace Rule30.Two.Six.Valve.Mux.Budget
open Scout (Line)
open Arithmetic (Tape)

abbrev Ports := Fin 4 → Int

def ports (z : Line) (y : Channels) (r start : Tape) (i t : Nat) : Ports :=
  fun p => z.sites (Panel.address y r start i t p)

/-- Six consecutive tap indices need not be adjacent physical cells. -/
def six (z : Line) (i : Nat) := List.ofFn fun j : Fin 6 => z.sites (i+j.val)

/-- Buffer either two operands or one command and its alarm. -/
inductive Payload where
  | operands (i : Nat)
  | feedback (i alarm : Nat)

def extra (z : Line) : Payload → List Int
  | .operands i => six z i
  | .feedback i alarm =>
    let j := z.sites i
    [j-2,j-1,j+1,z.sites (i+1),z.sites (i+2),z.sites alarm]

inductive Activity where
  | stationary (offset : Int)
  | setup
  | compare (p : Ports) (z : Line) (i : Nat) (u : Payload)

def controller : Activity → List Int
  | .stationary j => [j]
  | .setup => List.ofFn fun j : Fin 17 => -2+↑j.val
  | .compare p z i u => (-2)::(List.ofFn p ++ six z i ++ extra z u)

def budget (candidate : Int) (scan : Ports) (act : Activity) :=
  [candidate,candidate-1] ++ List.ofFn scan ++ controller act

theorem limit (c : Int) (p : Ports) (a : Activity) : (budget c p a).length≤23 := by
  cases a with
  | stationary | setup => simp [budget,controller]
  | compare _ _ _ u => cases u <;> simp [budget,controller,six,extra]

def Seen (xs : List Int) (x y : Row) := ∀ j, j∈xs → x j=y j

variable {x y : Row} {c : Int} {p q : Ports} {a : Activity} {z : Line} {i k : Nat}
variable {u : Payload}

theorem scout (h : Seen (budget c p a) x y) :
    x c=y c ∧ x (c-1)=y (c-1) ∧ ∀ d, x (p d)=y (p d) := by
  refine ⟨h _ (by simp [budget]),h _ (by simp [budget]),fun d => h _ ?_⟩
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨d,rfl⟩))

theorem sense (h : Seen (budget c p a) x y) : Seen (controller a) x y :=
  fun _ l => h _ (List.mem_append_right _ l)

theorem input {j : Int} (h : Seen (budget c p (.stationary j)) x y) : x j=y j :=
  sense h _ (by simp [controller])

theorem head (h : Seen (budget c p .setup) x y) : image x=image y := by
  have aux (n : Nat) (l : n≤17) :
      Plan.Packed.pack (fun i => x (-2+↑i)) n=Plan.Packed.pack (fun i => y (-2+↑i)) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have w : x (-2+↑n)=y (-2+↑n) := sense h _ (List.mem_ofFn.mpr ⟨⟨n,by omega⟩,rfl⟩)
      simp only [Plan.Packed.pack,w,ih (by omega)]
  exact aux 17 (Nat.le_refl _)

theorem query (h : Seen (budget c p (.compare q z i u)) x y) :
    x (-2)=y (-2) ∧ (∀ d, x (q d)=y (q d)) ∧ Seen (six z i) x y ∧ Seen (extra z u) x y := by
  have e := sense h
  exact ⟨e _ (.head _),
    fun d => e _ (.tail _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨d,rfl⟩)))),
    fun _ l => e _ (.tail _ (List.mem_append_left _ (List.mem_append_right _ l))),
    fun _ l => e _ (.tail _ (List.mem_append_right _ l))⟩

theorem data (h : Seen (six z i) x y) (l : k<6) :
    x (z.sites (i+k))=y (z.sites (i+k)) := h _ (List.mem_ofFn.mpr ⟨⟨k,l⟩,rfl⟩)

theorem target (h : Seen (budget c p (.compare q z i u)) x y) (d : Nat) :
    Pipe.agree i d (fun j => x (z.sites j))=Pipe.agree i d (fun j => y (z.sites j)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Pipe.agree,decide_eq_true_eq]
  have e (j : Fin 6) := data (query h).2.2.1 j.isLt
  exact ⟨fun f j => (e j).symm.trans (f j),fun f j => (e j).trans (f j)⟩

theorem operands (h : Seen (budget c p (.compare q z i (.operands k))) x y) :
    ∀ j, j<6 → x (z.sites (k+j))=y (z.sites (k+j)) :=
  fun _ e => data (query h).2.2.2 e

theorem command {n : Nat} (h : Seen (budget c p (.compare q z i (.feedback k n))) x y) :
    let j := z.sites k
    Echo.mask x j=Echo.mask y j ∧ Echo.delay x j=Echo.delay y j ∧
    x (j-1)=y (j-1) ∧ x (j-2)=y (j-2) ∧
    x (z.sites (k+1))=y (z.sites (k+1)) ∧ x (z.sites (k+2))=y (z.sites (k+2)) ∧
    x (z.sites n)=y (z.sites n) := by
  have e := (query h).2.2.2
  have b := e (z.sites k-1) (by simp [extra])
  have d := e (z.sites k-2) (by simp [extra])
  have f := e (z.sites k+1) (by simp [extra])
  exact ⟨by rw [Echo.mask,Echo.mask,b,d,f],by rw [Echo.delay,Echo.delay,f],b,d,
    e _ (by simp [extra]),e _ (by simp [extra]),e _ (by simp [extra])⟩

end Rule30.Two.Six.Valve.Mux.Budget
