import Rule30.QuickStopBinaryClock

/-! Tapes a0b0c followed by any finite list of pairs x0.
The mark is a one at phase zero. If the three initial
candidates all miss, every remaining one writes 10 on
phase one. No number of these further writes can mark. -/
namespace Rule30.Quick.Stop.Free.Port.Shelf
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open CTS (Config halted)

abbrev program := Loop.program
abbrev target := Loop.target

structure Head where
  a : Bool
  b : Bool
  c : Bool
deriving DecidableEq

structure Tape where
  h : Head
  u : Word
deriving DecidableEq

def blank : Head := ⟨false,false,false⟩
def lead (h : Head) : Word := [h.a,false,h.b,false,h.c]
def pad : Word → Word
  | [] => []
  | x::u => x::false::pad u

def unpad : Word → Word
  | x::_::u => x::unpad u
  | _ => []

theorem left (u : Word) : unpad (pad u)=u := by
  induction u with
  | nil => rfl
  | cons x u ih => rw [pad,unpad,ih]

theorem padded (u v : Word) : pad (u++v)=pad u++pad v := by
  induction u with
  | nil => rfl
  | cons x u ih => rw [List.cons_append,pad,pad,ih];rfl

theorem length (u : Word) : (pad u).length=2*u.length := by
  induction u with
  | nil => rfl
  | cons x u ih => rw [pad,List.length_cons,List.length_cons,List.length_cons,ih];omega

theorem member (u : Word) : true∈pad u ↔ true∈u := by
  induction u with
  | nil => rfl
  | cons x u ih => simp [pad,ih]

def tape (s : Tape) := lead s.h++pad s.u
def take : Word → Tape
  | a::_::b::_::c::u => ⟨⟨a,b,c⟩,unpad u⟩
  | _ => ⟨blank,[]⟩

theorem back (s : Tape) : take (tape s)=s := by
  change Tape.mk s.h (unpad (pad s.u))=s
  rw [left]

def current (s : Tape) := Flare.Focus.Path.state program (tape s)
def stamp (s : Tape) := Binary.elapsed program (tape s)
def hot (s : Tape) := s.h.a || s.h.b || s.h.c
def busy (s : Tape) := !hot s && decide (true∈s.u)
def stop (s : Tape) := if s.h.a then 0 else if s.h.b then 2 else 4
def Can (s : Tape) (i : Nat) := i≤stop s ∨ hot s=false ∧ Flare.Focus.Path.live program (tape s) i

def Good (c : Config program) :=
  ∃ u : Word,c=⟨⟨0,by decide⟩,false::pad u⟩ ∨ c=⟨⟨1,by decide⟩,pad u⟩

private theorem invariant {c : Config program} (h : Good c) :
    Good (CTS.next c) ∧ ¬target.marked c ∧ (true∈c.tape → true∈(CTS.next c).tape) := by
  obtain ⟨u,rfl|rfl⟩ := h
  · refine ⟨⟨u,.inr rfl⟩,fun m => ?_,?_⟩
    · exact Bool.false_ne_true (Option.some.inj m.2)
    intro g
    exact (List.mem_cons.mp g).resolve_left (by decide : true≠false)
  refine ⟨?_,fun m => ?_,?_⟩
  · cases u with
    | nil => exact ⟨[],.inr rfl⟩
    | cons x u =>
      cases x
      · exact ⟨u,.inl (by simp [CTS.next,program,Loop.program,pad])⟩
      refine ⟨u++[true],.inl ?_⟩
      rw [padded];simp [CTS.next,program,Loop.program,pad]
  · exact (by decide : (1:Nat)≠0) (congrArg Fin.val m.1)
  cases u with
  | nil => exact id
  | cons x u =>
    cases x
    · intro g
      exact (List.mem_cons.mp g).resolve_left (by decide : true≠false)
    intro _
    exact List.mem_append_right (false::pad u) (show true∈[true,false] by decide)

variable (s : Tape) {i j : Nat}

theorem cold (h : hot s=false) : s.h=blank := by
  unfold hot at h
  cases e : s.h with
  | mk a b c =>
    rw [e] at h
    cases a <;> cases b <;> cases c <;> first | contradiction | rfl

theorem remains (h : hot s=false) (i : Nat) :
    Good (current s i) ∧ (true∈s.u → true∈(current s i).tape) := by
  induction i with
  | zero =>
    change Good (CTS.initial program (tape s)) ∧ (true∈s.u → true∈tape s)
    rw [tape,cold s h]
    exact ⟨⟨false::false::s.u,.inl rfl⟩,fun g => List.mem_append_right _ ((member _).mpr g)⟩
  | succ i ih =>
    rw [current,Flare.Focus.Path.successor]
    have a := invariant ih.1
    exact ⟨a.1,fun g => a.2.2 (ih.2 g)⟩

theorem silent (h : hot s=false) (i : Nat) : ¬target.marked (current s i) :=
  (invariant (remains s h i).1).2.1

theorem running (h : busy s=true) (i : Nat) : ¬halted (current s i) := by
  simp [busy] at h
  intro g
  have v := (remains s h.1 i).2 h.2
  rw [show (current s i).tape=[] from g] at v
  contradiction

theorem more (h : busy s=true) (n : Nat) :
    ∃ i,n≤i ∧ ∃ w,(current s i).phase.val=1 ∧ (current s i).tape=true::w ∧
      (current s (i+1)).tape=w++[true,false] := by
  have y := running s h
  simp [busy] at h
  suffices ∀ m i,(current s i).tape.length<m →
      ∃ j,i≤j ∧ ∃ w,(current s j).phase.val=1 ∧ (current s j).tape=true::w ∧
      (current s (j+1)).tape=w++[true,false] by
    exact this (_+1) n (Nat.lt_succ_self _)
  intro m
  induction m with
  | zero => intro i hi;omega
  | succ m ih =>
    intro i hi
    cases a : (current s i).tape with
    | nil => exact False.elim (y i a)
    | cons x u =>
      cases x
      · have v : (current s (i+1)).tape=u := by
          rw [current,Flare.Focus.Path.successor,←current,CTS.next,a];rfl
        rw [a,List.length_cons] at hi
        obtain ⟨j,l,z⟩ := ih (i+1) (by rw [v];omega)
        exact ⟨j,by omega,z⟩
      have p : (current s i).phase.val=1 := by
        obtain ⟨v,z|z⟩ := (remains s h.1 i).1
        · rw [z] at a;simp at a
        rw [z]
      refine ⟨i,Nat.le_refl _,u,p,a,?_⟩
      rw [current,Flare.Focus.Path.successor,←current,CTS.next,a]
      simp [program,Loop.program,p]

end Rule30.Quick.Stop.Free.Port.Shelf

namespace Rule30.Quick.Stop.Free.Port.Shelf
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open CTS (Config halted)

private theorem zeros {w : Word} {c : Config program} {n : Nat}
    (e : c.tape=List.replicate n false++w) :
    (iterateSource CTS.next c n).tape=w ∧
    (∀ i<n,((iterateSource CTS.next c i).tape).head?=some false) := by
  induction n generalizing c with
  | zero =>
    rw [List.replicate_zero,List.nil_append] at e
    exact ⟨e,by intro i h;omega⟩
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append] at e
    have a := ih (c:=CTS.next c) (by rw [CTS.next,e];rfl)
    refine ⟨a.1,?_⟩
    intro i hi
    cases i
    · rw [iterateSource,e];rfl
    exact a.2 _ (by omega)

variable (s : Tape) {i j : Nat}

private theorem front :
    ∃ v,tape s=List.replicate (stop s) false++(hot s::v) := by
  unfold tape stop hot
  cases s.h with
  | mk a b c =>
    cases a
    · cases b
      · exact ⟨pad s.u,rfl⟩
      exact ⟨false::c::pad s.u,rfl⟩
    exact ⟨false::b::false::c::pad s.u,rfl⟩

theorem bound : stop s≤4 := by unfold stop;split <;> first | omega | split <;> omega

theorem before (h : Can s j) (l : i≤j) : Can s i := by
  rcases h with a|⟨a,b⟩
  · exact .inl (by omega)
  exact .inr ⟨a,fun k g => b k (by omega)⟩

theorem prior (h : Can s (i+1)) :
    ¬halted (current s i) ∧ ¬target.marked (current s i) := by
  rcases h with g|⟨a,b⟩
  · obtain ⟨v,p⟩ := front s
    have z : (current s i).tape.head?=some false :=
      (zeros (c:=CTS.initial program (tape s)) p).2 i g
    constructor
    · unfold halted
      intro d
      rw [d] at z
      contradiction
    exact fun m => Bool.false_ne_true (Option.some.inj (z.symm.trans m.2))
  exact ⟨b i (by omega),silent s a i⟩

theorem liveTo (l : Can s i) : Flare.Focus.Path.live program (tape s) i :=
  fun _ j => (prior s (before s l j)).1

theorem boundary :
    (target.marked (current s (stop s)) ↔ hot s=true) ∧
    ¬halted (current s (stop s)) := by
  obtain ⟨v,p⟩ := front s
  have g : (current s (stop s)).tape=hot s::v :=
    (zeros (c:=CTS.initial program (tape s)) p).1
  have e : (current s (stop s)).phase=target.mark := by
    rw [current,(Flare.Focus.Path.reaches (liveTo s (.inl (Nat.le_refl _)))).1]
    unfold stop
    split <;> first | decide | split <;> decide
  rw [Plan.Target.marked,halted,g,e]
  simp

theorem finalStep (h : Can s i) (v : ¬Can s (i+1)) :
    (hot s=true ∧ i=stop s) ∨ (hot s=false ∧ halted (current s i)) := by
  have b : ¬i+1≤stop s := fun a => v (.inl a)
  cases e : hot s
  · refine .inr ⟨rfl,Classical.byContradiction ?_⟩
    intro w
    apply v
    refine .inr ⟨e,?_⟩
    intro j l
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with a|rfl
    · exact liveTo s h j a
    exact w
  have a := h.resolve_right (fun g => Bool.false_ne_true (g.1.symm.trans e))
  exact .inl ⟨rfl,by omega⟩

theorem exhaust (h : hot s=false) (g : busy s=false) :
    Can s (tape s).length ∧ halted (current s (tape s).length) ∧
    ∀ i<(tape s).length,¬halted (current s i) := by
  simp [busy,h] at g
  have z : true∉tape s := by simp [tape,cold s h,lead,blank,member,g]
  have a (w : Word) (b : true∉w) : w=List.replicate w.length false++[] := by
    induction w with
    | nil => rfl
    | cons x w ih =>
      cases x
      · rw [List.length_cons,List.replicate_succ,List.cons_append,←ih (fun q => b (List.mem_cons_of_mem _ q))]
      exact False.elim (b (List.mem_cons_self ..))
  obtain ⟨y,p⟩ := zeros (c:=CTS.initial program (tape s)) (a (tape s) z)
  have l : Flare.Focus.Path.live program (tape s) (tape s).length := by
    intro i e k
    have v := p i e
    rw [show (iterateSource CTS.next (CTS.initial program (tape s)) i).tape=[] from k] at v
    contradiction
  exact ⟨.inr ⟨h,l⟩,y,l⟩

theorem early (h : i≤stop s) : stamp s i=3*(2^i-1) := by
  induction i with
  | zero => simp [stamp,Binary.elapsed,Flare.Focus.Path.state,iterateSource,CTS.initial]
  | succ i ih =>
    obtain ⟨v,p⟩ := front s
    have a : (current s i).tape.head?=some false :=
      (zeros (c:=CTS.initial program (tape s)) p).2 i h
    obtain ⟨u,x⟩ : ∃ u,(current s i).tape=false::u := by
      cases e : (current s i).tape with
      | nil => rw [e] at a;contradiction
      | cons b u => rw [e] at a; exact ⟨u,by rw [Option.some.inj a]⟩
    have y : (current s (i+1)).tape=u := by
      rw [current,Flare.Focus.Path.successor,←current,CTS.next,x];rfl
    have c := (Binary.crossed program i false u).2
    change Binary.age i (false::u)+(2^i*3+_*(0:Nat))=Binary.age (i+1) (u++[]) at c
    rw [Nat.mul_zero,Nat.add_zero,List.append_nil] at c
    let r := ih (by omega)
    change Binary.age i (current s i).tape-Binary.age 0 (tape s)=_ at r
    change Binary.age (i+1) (current s (i+1)).tape-Binary.age 0 (tape s)=_
    rw [x] at r
    rw [y,←c,Nat.pow_succ]
    have g := Nat.two_pow_pos i
    cases i with
    | zero =>
      change tape s=false::u at x
      rw [x];omega
    | succ i =>
      rw [Nat.pow_succ] at r ⊢
      have w := Nat.two_pow_pos i
      omega

end Rule30.Quick.Stop.Free.Port.Shelf
