import Rule30.BobbinLogicTailMirror

/-! A smaller left operand enters a two-sweep cycle. A larger left
operand gains one high for each marker every three sweeps. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror
set_option Elab.async false

def Safe (p d : Digit) := d≠3 ∧ (p=4 ∨ d≠4)
instance (p d : Digit) : Decidable (Safe p d) := by unfold Safe;infer_instance
def fixed (p : Digit) := p=0 ∨ p=4
instance (p : Digit) : Decidable (fixed p) := by unfold fixed;infer_instance

variable {p : Digit} {w : Tape}

theorem steady (h : Over (Safe p) w) :
    send p w=⟨p,w.flatMap (put p)⟩ := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    have e := h d (List.mem_cons_self ..)
    rw [send.cons,next,if_neg e.1,ih (fun i t => h i (List.mem_cons_of_mem _ t))]
    rfl

theorem closed (g : fixed p) (h : Over (Safe p) w) :
    Over (Safe p) (w.flatMap (put p)) := by
  intro i e
  obtain ⟨d,v,u⟩ := List.mem_flatMap.mp e
  exact (show ∀p d i,fixed p → Safe p d → i∈put p d → Safe p i by decide)
    p d i g (h d v) u

theorem live (g : fixed p) (h : Over (Safe p) w) (e : w≠[]) : ¬drains ⟨p,w⟩ := by
  rintro ⟨n,t⟩
  induction n generalizing w with
  | zero => exact e t
  | succ n ih =>
    rw [Nat.add_comm,turns.add,show turns ⟨p,w⟩ 1=send p w from rfl,steady h] at t
    apply ih (closed g h) _ t
    cases w with
    | nil => contradiction
    | cons d w =>
      intro z
      exact (show ∀p d,Safe p d → put p d≠[] by decide) p d
        (h d (List.mem_cons_self ..)) (List.append_eq_nil_iff.mp z).1

def burst (d : Digit) : Tape := if d=1 then [1] else [1,d]
def rate (w : Tape) := (w.filter (· != 1)).length

theorem spin (h : Over (Safe 0) w) : turns ⟨0,w⟩ 2=⟨0,w⟩ := by
  change turn (send 0 w)=_
  rw [steady h]
  change send 0 _=_
  rw [steady (closed (.inl rfl) h),List.flatMap_assoc]
  induction w with
  | nil => rfl
  | cons d w ih =>
    have e := (show ∀d,Safe 0 d → (put 0 d).flatMap (put 0)=[d] by decide)
      d (h d (List.mem_cons_self ..))
    rw [List.flatMap_cons,e]
    exact congrArg (pre [d]) (ih (fun i t => h i (List.mem_cons_of_mem _ t)))

theorem triple (h : Over (Safe 4) w) :
    turns ⟨4,w⟩ 3=⟨4,w.flatMap burst⟩ := by
  have g : fixed 4 := .inr rfl
  change turn (turn (send 4 w))=_
  rw [steady h]
  change turn (send 4 _)=_
  rw [steady (closed g h)]
  change send 4 _=_
  rw [steady (closed g (closed g h)),List.flatMap_assoc,List.flatMap_assoc]
  induction w with
  | nil => rfl
  | cons d w ih =>
    have e := (show ∀d,Safe 4 d →
      (put 4 d).flatMap (fun a => (put 4 a).flatMap (put 4))=burst d by decide)
      d (h d (List.mem_cons_self ..))
    rw [List.flatMap_cons,List.flatMap_cons,e]
    exact congrArg (pre (burst d)) (ih (fun i t => h i (List.mem_cons_of_mem _ t)))

theorem counts (w : Tape) :
    (w.flatMap burst).length=w.length+rate w ∧ rate (w.flatMap burst)=rate w := by
  unfold rate
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons d w ih =>
    by_cases e : d=1
    · subst d;simp [burst,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    simp [burst,e,ih]
    omega

theorem grow (h : Over (Safe 4) w) (n : Nat) :
    (turns ⟨4,w⟩ (3*n)).ones.length=w.length+n*rate w := by
  induction n generalizing w with
  | zero => simp [turns]
  | succ n ih =>
    have l : Over (Safe 4) (w.flatMap burst) := by
      intro i e
      obtain ⟨d,v,u⟩ := List.mem_flatMap.mp e
      exact (show ∀d i,Safe 4 d → i∈burst d → Safe 4 i by decide) d i (h d v) u
    rw [Nat.mul_succ,Nat.add_comm,turns.add,triple h,ih l,(counts w).1,(counts w).2,Nat.succ_mul]
    omega

def result (s : State) : Ordering → Prop
  | .eq => s.ones=[]
  | .lt => s.write=0 ∧ Over (Safe 0) s.ones ∧ 2∈s.ones
  | .gt => s.write=4 ∧ Over (Safe 4) s.ones ∧ 2∈s.ones

theorem mismatch (a b : Bool) (h : a≠b) (x y : HiddenTile.Ivy.Fifo.Word) :
    result (turns (board (a::x) (b::y)) 2) (compare a b) := by
  rw [pop]
  have t : (2:Digit)∈west x++(east y).map (shift (select a b)) :=
    List.mem_append.mpr (.inl (two x))
  have e : Over (Safe (select a b)) (west x++(east y).map (shift (select a b))) := by
    apply Over.join
    · exact fun d v => (show ∀a b d,West d → Safe (select a b) d by decide)
        a b d (westOK x d v)
    intro i v
    obtain ⟨d,l,rfl⟩ := List.mem_map.mp v
    exact (show ∀a b d,a≠b → East d → Safe (select a b) (shift (select a b) d) by decide)
      a b d h (eastOK y d l)
  cases a <;> cases b <;> first | contradiction | exact ⟨rfl,e,t⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror
