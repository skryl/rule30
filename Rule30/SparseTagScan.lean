import Rule30.SparseTag

/-!
A single sweep of the original tape. Record each potential mark
as a separate literal. On an unaligned input the seven-bit tiles
are read in one of six wrong positions on the next pass.
-/
namespace Rule30.SparseTag

structure Output where
  phase : Phase
  queue : Line
  flags : Bits
  deriving DecidableEq

def carry (q : Phase) : Phase := ⟨(q.val+1)%14,by omega⟩
def outgoing (q : Phase) (b : Bool) := if b then send q else []
def alert (q : Phase) (b : Bool) := decide (q.val=3) && b

def sample (q : Phase) (b : Bool) : Bits := if q.val=3 then [b] else []

theorem bit (q : Phase) (b : Bool) : alert q b=true ↔ true∈sample q b := by
  by_cases h : q.val=3 <;> simp [alert,sample,h] <;> exact eq_comm

def scan (q : Phase) : Bits → Output
  | [] => ⟨q,[],[]⟩
  | b::bs =>
    let r := scan (carry q) bs
    ⟨r.phase,outgoing q b++r.queue,sample q b++r.flags⟩

theorem one (q : Phase) (b : Bool) :
    Sweep q [b] (carry q) (stream (outgoing q b)) (alert q b=true) := by
  constructor
  · intro w
    cases b
    · change atPhase (carry q) w=atPhase (carry q) (w++[])
      rw [List.append_nil]
    rfl
  intro w
  have g : Mark (atPhase q ([b]++w)) ↔ alert q b=true := by
    simp only [Mark,Plan.Target.marked,target,atPhase,List.cons_append,List.nil_append,
      List.head?_cons,Option.some.injEq,alert,Bool.and_eq_true,decide_eq_true_eq]
    rw [Fin.ext_iff]
  constructor
  · intro h
    exact ⟨0,Nat.zero_lt_succ _,g.mpr h⟩
  rintro ⟨n,l,h⟩
  change n<1 at l
  rw [show n=0 by omega] at h
  exact g.mp h


theorem pass (q : Phase) (w : Bits) :
    Sweep q w (scan q w).phase (stream (scan q w).queue) (true∈(scan q w).flags) := by
  induction w generalizing q with
  | nil => exact (idle q).iff (by simp [scan])
  | cons b bs ih =>
    have g := (one q b).join (ih (carry q))
    simp only [scan,stream,List.flatMap_append]
    exact g.iff (by rw [List.mem_append,bit])

theorem initial (w : Bits) :
    Reaches (CTS.initial program w) ↔
      (true∈(scan 0 w).flags ∨ Live (scan 0 w).phase (scan 0 w).queue) :=
  (pass 0 w).whole

theorem size (q : Phase) (w : Bits) :
    (scan q w).phase.val=(q.val+w.length)%14 ∧
    (scan q w).queue.length≤w.length ∧ (scan q w).flags.length≤w.length := by
  induction w generalizing q with
  | nil => simp [scan,Nat.mod_eq_of_lt q.isLt]
  | cons b bs ih =>
    have h := ih (carry q)
    have a : (outgoing q b).length≤1 := (by decide +kernel :
      ∀ i x, (outgoing i x).length≤1) q b
    simp only [scan,List.length_append,List.length_cons]
    have l : (sample q b).length≤1 := by unfold sample; split <;> simp
    have c : (carry q).val=(q.val+1)%14 := rfl
    omega

end Rule30.SparseTag
