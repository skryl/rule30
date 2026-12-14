import Rule30.WatchHeadBalancesCount

/-!
A physical input has a leftmost one, a rightmost one at the top of
the moving circuit and only finitely many cells in between. All
cells between the left endpoint and the circuit are unrestricted.
-/
namespace Rule30.HeadBalances
open PhaseReader (atSite shift)
open Ruler (frame)

theorem translated (x : Row) (j : Int) (t : Nat) :
    atSite (run x t) (j+t) = frame (atSite x j) t := by
  funext i
  rw [atSite,frame,shift]
  congr 1
  omega

structure Form (x : Row) (l j : Int) (v : Bits) : Prop where
  left : Center.Edge x l
  port : Port (atSite x j) v

def Holds (x : Row) (s : Counts) := Form x s.left s.right s.bits

def observe (x : Row) (l r : Int) : Counts :=
  ⟨amount (-l) (x (r-19)),amount (r-5) (x (r-20)),x (r-18),
    decide ((r-5)%1024=512),x (r-21),x (r-22)⟩

def patch (l j : Int) (v : Bits) : Row := fun i =>
  if i<j-17 then decide (i=l) else v.word.testBit (i-j+17).toNat

def seed (s : Counts) := patch s.left s.right s.bits

variable {l j : Int} {x : Row} {v : Bits} {s : Counts}

theorem prepared (h : l<j-17) (v : Bits) : Form (patch l j v) l j v := by
  constructor
  · constructor
    · simp [patch,h]
    intro i hi
    simp [patch,show i<j-17 by omega,show i≠l by omega]
  intro i
  rw [atSite,patch,if_neg (by omega),show (j+(-17+↑i)-j+17).toNat=i by omega]

theorem Form.right (h : Form x l j v) :
    x (j+5)=true ∧ ∀ i>j+5, x i=false := by
  constructor
  · exact (h.port.header (i:=5) (by decide)).trans (by decide)
  intro i hi
  have u := h.port.header (i:=i-j) (by omega)
  rw [atSite,show j+(i-j)=i by omega,HeadSplit.above _ _ _ (by omega)] at u
  exact u

theorem Form.next (h : Form x l j v) : Form (run x 512) (l-512) (j+512) v.step := by
  refine ⟨h.left.after 512,?_⟩
  rw [show j+512=j+↑(512:Nat) by omega,translated]
  exact h.port.step

theorem installed (s : Counts) : Holds (seed s) s := by
  have u := s.bounds
  exact prepared (by omega) _

theorem Holds.advance (h : Holds x s) : Holds (run x 512) s.next := by
  rw [Holds,s.edges.1,s.edges.2,s.bits_next]
  exact Form.next h

theorem Holds.read (h : Holds x s) :
    Center.Edge x s.left ∧ (x (s.right+5)=true ∧ ∀ i>s.right+5, x i=false) ∧
    observe x s.left (s.right+5)=s := by
  refine ⟨Form.left h,Form.right h,?_⟩
  obtain ⟨q,a,b,u,w⟩ := (Form.port h).read
  simp only [atSite,Counts.bits] at q a b u w
  rw [observe,show s.right+5-19=s.right+(-14) by omega,
    show s.right+5-20=s.right+(-15) by omega,show s.right+5-18=s.right+(-13) by omega,
    show s.right+5-21=s.right+(-16) by omega,show s.right+5-22=s.right+(-17) by omega,
    Int.add_sub_cancel,q,a,b,u,w,Counts.left,Counts.right,Int.neg_neg,
    amount_eq,amount_eq,phase_eq]

theorem Holds.always (h : Holds x s) (m : Nat) : Holds (run x (512*m)) (s.iterate m) := by
  induction m with
  | zero => exact h
  | succ m ih => rw [Nat.mul_succ,run_add,Counts.iterate];exact ih.advance

theorem simulation (s : Counts) (m : Nat) :
    let x := run (seed s) (512*m)
    let a := s.iterate m
    Holds x a ∧ observe x a.left (a.right+5)=a ∧
    observe (run x 512) a.next.left (a.next.right+5)=a.next := by
  have h := (installed s).always m
  exact ⟨h,h.read.2.2,h.advance.read.2.2⟩

theorem unbounded (s : Counts) (m : Nat) :
    let a := s.iterate (2*m)
    let x := run (seed s) (1024*m)
    let w := observe x a.left (a.right+5)
    w.a=s.a+m ∧ w.b=s.b+m := by
  dsimp only
  rw [show 1024*m=512*(2*m) by omega,(simulation s (2*m)).2.1]
  exact ⟨(s.together m).1,(s.together m).2.1⟩

theorem transfer_repeats (h : Holds x s) (m : Nat) :
    let y := atSite x s.right
    transfer (frame y (16*m))=HeadSplit.state 4 15 (31+m) ∧
    (HeadContact.Reaches (frame y (16*m)) driver.site (driver.distance 5) ↔ 32∣m) :=
  ⟨(Form.port h).balances m,(Form.port h).when m⟩

end Rule30.HeadBalances
