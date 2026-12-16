import Rule30.DoubleRelayBobbinTrackPostFlashBankReport

/-! Collect literal symbols in order. No stored source word is
supplied to any of the readers. Later pairs that do not write are
skipped according to the observed second bit. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Bank
open Rotor.Front.Pair.Compass.Queue.Flare
set_option Elab.async false

inductive Read where | initial | written | delayed | emit | keep
  deriving DecidableEq

def part (q : Read) (n r : Nat) (f : Nat → Row) (i : Nat) : Bits :=
  let t := 65*i
  let j := pin n i+shift n r
  match q with
  | .initial => [f (t+1) (j-1), f (t+2) (j-1)]
  | .written => [f (t+3) (j+1), f (t+3) (j+2)]
  | .delayed => [f (t+3) (j+1),f (t+4) (j+2)]
  | .emit => if f (t+4) (j+2) then [f (t+6) (j-1),f (t+6) j] else []
  | .keep => if f (t+4) (j+2) then [f (t+3) (j+1),f (t+4) (j+2)] else []

def read (q : Read) (n r : Nat) (f : Nat → Row) := (List.range n).flatMap (part q n r f)

def layout (q : Read) (u v : Bits) : Bits :=
  match q with
  | .initial => Reel.input u
  | .written | .delayed => Reel.written v
  | .emit | .keep => Reel.emitted v

variable {z : Nat → Bits} {n : Nat}

theorem Book.prefixes (g : Book n z) (r : Nat) (q : Read) (k : Nat) (h : k≤n) :
    (List.range k).flatMap (part q n r (movie n z r))=
      layout q ((z r).take k) ((z (r+1)).take k) := by
  induction k with
  | zero => cases q <;> rfl
  | succ k ih =>
    have l : k<n := by omega
    have v := g.read r l
    rw [List.range_succ,List.flatMap_append,ih (by omega),List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.take_succ_eq_append_getElem
        (show k<(z r).length by rwa [g]),List.take_succ_eq_append_getElem
        (show k<(z (r+1)).length by rwa [g])]
    cases q with
    | initial => simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,part,layout,Reel.input,v.first,v.second]
    | written => simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,part,layout,Reel.written,v.low,v.bit]
    | delayed => simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,part,layout,Reel.written,v.low,v.again]
    | emit =>
      rw [layout,layout,Reel.update]
      simp only [part,v.again,v.fresh.1,v.fresh.2]
      cases (z (r+1))[k]'(by rwa [g]) <;> rfl
    | keep =>
      rw [layout,layout,Reel.update]
      simp only [part,v.again,v.low]
      cases (z (r+1))[k]'(by rwa [g]) <;> rfl

theorem Book.decode (g : Book n z) (r : Nat) (q : Read) :
    Bank.read q n r (movie n z r)=layout q (z r) (z (r+1)) := by
  have h := g.prefixes r q n (Nat.le_refl _)
  rwa [List.take_of_length_le (show (z r).length≤n by rw [g];omega),
    List.take_of_length_le (show (z (r+1)).length≤n by rw [g];omega)] at h

/-- All read times and positions depend only on the width and the round. -/
def receive (v : Bits) (r : Nat) (q : Read) :=
  read q v.length r (fun t => run (row v) (period v.length*r+t))

theorem decode (v : Bits) (r : Nat) (q : Read) : receive v r q=layout q v v := by
  have g : Book v.length (fun _ => v) := fun _ => rfl
  rw [receive,show (fun t => run (row v) (period v.length*r+t))=
    movie v.length (fun _ => v) r by funext t;exact (unedited v r t).symm]
  exact g.decode r q

/-- The first whole residual is a generated 2n-bit word. The second
pass keeps one pair per surviving high. Each later sweep reads and
emits precisely that smaller population in order. -/
theorem autonomous (v : Bits) (r : Nat) :
    receive v 0 .initial=Reel.input v ∧
    Reel.source v (2*v.length)=Reel.low (receive v 0 .written) ∧
    receive v 1 .delayed=receive v 0 .written ∧
    Reel.source v (4*v.length)=Reel.low (receive v 1 .emit) ∧
    receive v (r+2) .keep=receive v (r+1) .emit ∧
    Reel.source v (4*v.length+2*r*v.count true)=Reel.low (receive v (r+1) .emit) := by
  simp only [decode,layout,Reel.generated,Reel.surviving]
  refine ⟨True.intro,True.intro,True.intro,rfl,True.intro,?_⟩
  by_cases h : true∈v
  · rw [show 4*v.length+2*r*v.count true=2*(2*v.length+r*v.count true) by
        rw [Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc],
        Reel.even (.inr h),Reel.final (by omega)]
    rfl
  rw [List.count_eq_zero.mpr h,Nat.mul_zero,Nat.add_zero,Reel.finished h]
  simp [Reel.emitted,List.count_eq_zero.mpr h]
  rfl

/-- Two equal-length inputs with identical late data words must agree. -/
theorem distinct {u v : Bits} (r : Nat)
    (e : receive u r .delayed=receive v r .delayed) : u=v := by
  rw [decode,decode] at e
  change Reel.written u=Reel.written v at e
  induction u generalizing v with
  | nil =>
    cases v
    · rfl
    simp [Reel.written] at e
  | cons a u ih =>
    cases v with
    | nil => simp [Reel.written] at e
    | cons b v =>
      change false::a::Reel.written u=false::b::Reel.written v at e
      simp only [List.cons.injEq] at e
      rw [e.2.1,ih e.2.2]

end Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Bank
