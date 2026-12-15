import Rule30.DoubleRelayBlocksEdit

/-!
A three-flag online controller on a width-only clock. It reads
the first high cell on each header. On an active group it also
reads the live guarded bit. The next slot never depends on a later
sample. The global schedule can be issued before any input bits
are chosen.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Blocks
open Fixed (Bits)

inductive Clock where
  | header | debit | bias | credit | last | judge
  deriving Repr, DecidableEq

def Clock.ticks : Clock → Nat
  | .header | .judge => 2
  | _ => 5

def line (k : Clock) : Nat → Nat → List Clock
  | 0,_ => []
  | w+1,j => .header::(List.replicate j k++line k w (2*j))

def clock : Nat → List Clock
  | 0 => [.judge]
  | w+1 => line .debit w 1 ++ [.header,.bias] ++ line .credit w 1 ++ [.last] ++ clock w

structure Flags where
  on : Bool
  pending : Bool
  bit : Bool
  deriving Repr, DecidableEq

def reset (b : Bool) : Flags := ⟨b,false,false⟩

def issue (s : Flags) (c : Clock) (r : Bool) : Token × Flags :=
  match c with
  | .header => (.hear r,{s with bit:=r})
  | .debit => (if s.bit then .use work else .idleY,s)
  | .bias => (middle s.on s.bit,s)
  | .credit => (if s.bit && s.pending then .use give else .idleX,
      {s with pending:=s.pending || s.bit})
  | .last => (close s.pending,reset s.pending)
  | .judge => (.use .finish,reset false)

def online : List Clock → Flags → Row → Int → List Report
  | [],_,_,_ => []
  | c::cs,s,x,j =>
    let input := if c=Clock.header then x (j-18) else false
    let pair := issue s c input
    pair.1.emit (x j)++online cs pair.2 (run x (13*c.ticks)) (j-9*c.ticks)

def Fits (s : Flags) (c : Clock) (o : Token) (v : Flags) :=
  match o with
  | .hear b => c=Clock.header ∧ issue s c b=(o,v)
  | _ => c≠Clock.header ∧ issue s c false=(o,v)

inductive PathOf : Flags → List Clock → Path → Flags → Prop
  | nil (s : Flags) : PathOf s [] [] s
  | more {s u v : Flags} {c cs o p} (e : Fits s c o u) (a : PathOf u cs p v) :
      PathOf s (c::cs) (o::p) v

variable {s u v : Flags} {cs ds : List Clock} {p r : Path}

theorem PathOf.join (h : PathOf s cs p u) (e : PathOf u ds r v) :
    PathOf s (cs++ds) (p++r) v := by
  induction h with
  | nil => exact e
  | more a _ ih => exact .more a (ih e)

theorem PathOf.one {c : Clock} {o : Token} (e : Fits s c o u) : PathOf s [c] [o] u :=
  .more e (.nil _)

theorem PathOf.turn (b : Bool) (s : Flags) :
    PathOf s [.header] [.hear b] {s with bit:=b} := .one ⟨rfl,rfl⟩

theorem PathOf.repeat {c : Clock} {o : Token} (e : Fits s c o s) (j : Nat) :
    PathOf s (List.replicate j c) (List.replicate j o) s := by
  induction j with
  | zero => exact .nil _
  | succ j ih => exact .more e ih

theorem debitLine (bs : Bits) (j : Nat) (s : Flags) :
    ∃ b, PathOf s (line .debit bs.length j) (ys bs j) {s with bit:=b} := by
  induction bs generalizing j s with
  | nil => exact ⟨s.bit,.nil _⟩
  | cons b bs ih =>
    let g := {s with bit:=b}
    have e : PathOf g (List.replicate j .debit) (earn b j) g := by
      apply PathOf.repeat
      cases b <;> exact ⟨by decide,rfl⟩
    obtain ⟨a,h⟩ := ih (2*j) g
    exact ⟨a,(PathOf.turn b s).join (e.join h)⟩

theorem creditBlock (s : Flags) (j : Nat) (h : 0<j) :
    PathOf s (List.replicate j .credit) (pay s.bit s.pending j)
      {s with pending:=s.pending || s.bit} := by
  cases j with
  | zero => omega
  | succ j =>
    rcases s with ⟨a,k,b⟩
    cases b with
    | false =>
      cases k <;> exact PathOf.repeat (c:=.credit) (o:=.idleX) ⟨by decide,rfl⟩ _
    | true =>
      cases k with
      | true => exact PathOf.repeat (c:=.credit) (o:=.use give) ⟨by decide,rfl⟩ _
      | false =>
        apply PathOf.more (u:=⟨a,true,true⟩) (o:=.idleX) (c:=.credit) ⟨by decide,rfl⟩
        exact PathOf.repeat (c:=.credit) (o:=.use give) ⟨by decide,rfl⟩ _

theorem creditLine (bs : Bits) (j : Nat) (s : Flags) (l : 0<j) :
    ∃ b, PathOf s (line .credit bs.length j) (xs bs j s.pending)
      ⟨s.on,s.pending || any bs,b⟩ := by
  induction bs generalizing j s with
  | nil => rw [show any []=false by rfl,Bool.or_false];exact ⟨s.bit,.nil _⟩
  | cons b bs ih =>
    let g := {s with bit:=b}
    let y := {g with pending:=s.pending || b}
    obtain ⟨a,h⟩ := ih (2*j) y (by omega)
    have e := (PathOf.turn b s).join ((creditBlock g j l).join h)
    refine ⟨a,?_⟩
    rw [show any (b::bs)=(b || any bs) by simp [any],←Bool.or_assoc]
    exact e

theorem runningPath (bs : Bits) (active : Bool) :
    PathOf (reset active) (clock bs.length) (plan bs active) (reset false) := by
  induction bs generalizing active with
  | nil => exact .one ⟨by decide,rfl⟩
  | cons b bs ih =>
    obtain ⟨f,h⟩ := debitLine bs 1 (reset active)
    let r : Flags := ⟨active,false,b⟩
    have g : PathOf r [.bias] [middle active b] r := by
      apply PathOf.one;cases active <;> exact ⟨by decide,rfl⟩
    obtain ⟨v,t⟩ := creditLine bs 1 r (by decide)
    have e : PathOf ⟨active,any bs,v⟩ [.last] [close (any bs)] (reset (any bs)) := by
      apply PathOf.one
      cases any bs <;> exact ⟨by decide,rfl⟩
    simp only [r,Bool.false_or] at t
    exact (((h.join ((PathOf.turn b _).join g)).join t).join e).join (ih _)

end Rule30.Two.Feedback.Five.Watch.Fold.Blocks
