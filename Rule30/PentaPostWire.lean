import Rule30.PentaPostLead

/-! Causal masks on a bare stationary column. Any chosen sequence
of reports determines a unique sequence of raw readings. Every
finite prefix has a realization with both exterior tails blank. -/
namespace Rule30.Penta.Post
set_option Elab.async false

def Prior (mask : Signal → Signal) :=
  ∀ ⦃q q' : Signal⦄ ⦃d : Nat⦄, (∀ i<d,q i=q' i) → mask q d=mask q' d

def wire (mask : Signal → Signal) (reports : Signal) (d : Nat) : Bool :=
  reports d ^^ mask (fun i => if _h : i<d then wire mask reports i else false) d
termination_by d

variable {mask : Signal → Signal} (a : Prior mask) (r : Signal)
include a

theorem wired (d : Nat) : wire mask r d = (r d ^^ mask (wire mask r) d) := by
  conv => lhs;rw [wire]
  congr 1
  apply a
  intro i e
  rw [dif_pos e]

theorem prescribed (d : Nat) : (wire mask r d ^^ mask (wire mask r) d) = r d := by
  conv => lhs;lhs;rw [wired a]
  simp

theorem enforced (q : Signal) (e : ∀d,(q d ^^ mask q d)=r d) : q=wire mask r := by
  funext d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    rw [wired a,←e d,a ih]
    simp

theorem dispatch (x : Row) (f : Clear x) :
    (∀ d,(trace x d ^^ mask (trace x) d)=r d) ↔ x=install (wire mask r) := by
  rw [←unique f]
  constructor
  · exact enforced a r _
  intro h d
  rw [h,prescribed a]

omit a
def patch (q : Signal) (n : Nat) : Row :=
  fun i => if -↑n<i then install q i else false

variable (q : Signal) (n : Nat)

theorem patch_clear : Clear (patch q n) := by
  intro i h
  rw [patch,if_pos (by omega),blank q _ h]

theorem patch_small : Bounded (patch q n) := by
  refine ⟨n,fun i h => ?_⟩
  rw [patch,if_neg (by omega)]

theorem patch_trace (d : Nat) (e : d<n) : trace (patch q n) d=q d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    have y := word_at (patch_clear q n) d
    rw [patch,if_pos (by omega),west,word,word,read,read,
      causal (q':=q) (fun i h => ih i h (by omega)),Bool.xor_left_inj] at y
    exact y

include a in
theorem partial_dispatch (d : Nat) (h : d<n) :
    let z := trace (patch (wire mask r) n)
    (z d ^^ mask z d)=r d := by
  dsimp only
  rw [patch_trace _ _ _ h,a (q':=wire mask r) (fun i l => patch_trace _ _ _ (by omega)),
    prescribed a]

end Rule30.Penta.Post
