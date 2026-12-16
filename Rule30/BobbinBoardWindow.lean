import Rule30.WatchedPass
import Rule30.TwoCM

/-! A bounded alarm test that takes only the physical encoding and its
input. The encoding need not expose the installer, its schedule, the
source program, a simulated tape, or even the final live site. -/
namespace Rule30.ForwardLoom.Bobbin.BoardBound
open Watched (alarm)
set_option Elab.async false

def Last (x : Row) (r : Nat) :=
  x r=true ∧ ∀ i : Int, ↑r<i → x i=false

def Prompt (x : Row) :=
  ∃ r, Last x r ∧ (alarm.eventually x → ∃ t, 4*t<13*r ∧ alarm.fires (run x t))

def rightEnd (e : Encoding) (w : List Bool) : Nat :=
  (e.start w+↑(e.data w).length).toNat

def budget (e : Encoding) (w : List Bool) := 13*rightEnd e w/4

/-- A last high cannot lie in a periodic tail, even if the given
presentation uses an unknown right period and arbitrary padding. -/
theorem beforeEnd {e : Encoding} {w : List Bool} {r : Nat}
    (h : Last (e.row w) r) : r<rightEnd e w := by
  have step := e.right.positive
  by_cases a : (↑r:Int)<e.start w+↑(e.data w).length
  · unfold rightEnd
    omega
  have period (i : Int) (b : e.start w+↑(e.data w).length≤i) :
      e.row w i=e.right.read ((i-e.start w).toNat-(e.data w).length) := by
    rw [Encoding.row,if_neg (by omega),dif_neg (by omega)]
  have p := h.1
  have q := h.2 (↑r+↑e.right.bits.length) (by omega)
  rw [period _ (by omega)] at p q
  have cycle (n : Nat) : e.right.read (n+e.right.bits.length)=e.right.read n := by
    apply congrArg e.right.bits.get
    apply Fin.ext
    exact Nat.add_mod_right _ _
  rw [show (↑r+↑e.right.bits.length-e.start w).toNat-(e.data w).length=
    ((↑r-e.start w).toNat-(e.data w).length)+e.right.bits.length by omega,
    cycle] at q
  exact (Bool.noConfusion (p.symm.trans q))

theorem bounded {e : Encoding} {w : List Bool} (h : Prompt (e.row w)) :
    alarm.eventually (e.row w) ↔
      ∃ t, t≤budget e w ∧ alarm.fires (run (e.row w) t) := by
  obtain ⟨r,l,a⟩ := h
  refine ⟨fun x => ?_,fun ⟨t,_,f⟩ => ⟨t,f⟩⟩
  obtain ⟨t,b,f⟩ := a x
  have := beforeEnd l
  exact ⟨t,by unfold budget;omega,f⟩

/-- Fill one finite light cone and discard both ends after each tick. -/
def segment (x : Row) (i : Int) : Nat → List Bool
  | 0 => []
  | n+1 => x i::segment x (i+1) n

def shrink : List Bool → List Bool
  | a::b::c::v => localRule a b c::shrink (b::c::v)
  | _ => []

def sample (v : List Bool) (n : Nat) : Bool :=
  (v[n]? == some false) && (v[n+1]? == some true)

def scan : Nat → List Bool → Bool
  | 0,v => sample v 0
  | n+1,v => sample v (n+1) || scan n (shrink v)

def answer (e : Encoding) (w : List Bool) :=
  let n := budget e w
  scan n (segment (e.row w) (-↑n) (2*n+2))

theorem shrink_eq (x : Row) (i : Int) (n : Nat) :
    shrink (segment x i (n+2))=segment (step x) (i+1) n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [segment,segment,segment,shrink,segment]
    congr 1
    · rw [step,show i+1-1=i by omega]
    exact ih (i+1)

theorem get_segment (x : Row) (i : Int) (n j : Nat) (h : j<n) :
    (segment x i n)[j]?=some (x (i+↑j)) := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    rw [segment]
    cases j with
    | zero => simp
    | succ j =>
      rw [List.getElem?_cons_succ,ih _ _ (by omega),show i+1+↑j=i+↑(j+1:Nat) by omega]

theorem sample_eq (x : Row) (n : Nat) :
    sample (segment x (-↑n) (2*n+2)) n=true ↔ alarm.fires x := by
  rw [sample,get_segment _ _ _ _ (by omega),get_segment _ _ _ _ (by omega),
    show -↑n+↑n=(0:Int) by omega,show -↑n+↑(n+1:Nat)=(1:Int) by omega,Watched.alarm_iff]
  simp

theorem scan_eq (x : Row) (n : Nat) :
    scan n (segment x (-↑n) (2*n+2))=true ↔
      ∃ t, t≤n ∧ alarm.fires (run x t) := by
  induction n generalizing x with
  | zero =>
    rw [scan,sample_eq]
    simp [run]
  | succ n ih =>
    rw [scan,Bool.or_eq_true,sample_eq,shrink_eq,
      show -↑(n+1:Nat)+(1:Int)= -↑n by omega,show 2*(n+1)=2*n+2 by omega,ih]
    constructor
    · rintro (f|⟨t,l,f⟩)
      · exact ⟨0,by omega,f⟩
      exact ⟨1+t,by omega,by rw [run_add];exact f⟩
    rintro ⟨t,l,f⟩
    cases t with
    | zero => exact Or.inl f
    | succ t =>
      rw [Nat.add_comm t,run_add] at f
      exact Or.inr ⟨t,by omega,f⟩

theorem exactAnswer {e : Encoding} {w : List Bool} (h : Prompt (e.row w)) :
    answer e w=true ↔ alarm.eventually (e.row w) :=
  (scan_eq _ _).trans (bounded h).symm

end Rule30.ForwardLoom.Bobbin.BoardBound
